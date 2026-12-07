module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M.
   Martin, "A Combinatorial Model of Interference in Frequency Hopping Schemes",
   arXiv:1508.02570 (v1), https://arxiv.org/abs/1508.02570v1. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_1508_02570.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming Group Correlation and Unjammed Throughput Measures

This module formalizes Hamming group correlation `G(X, U)`, the correlation upper bound
`G(X, U) ≤ w * H_m(S)`, and the individual, subset, and scheme-level worst-case and average
`w`-throughput measures for frequency hopping schemes under group-wise mutual interference.

## Main declarations

* `Papers.arxiv_1508_02570.hammingGroupCorr`: number of time slots in which sequence `X` collides
  with at least one interfering sequence in `U` (Definition 3.1, Equation (5), `main.tex:354-365`).
* `Papers.arxiv_1508_02570.hammingGroupCorr_le_mul_maxSetCorr`: upper bound `G(X, U) ≤ w * H_m(S)`
  (Lemma 3.2, `main.tex:373-377`).
* `Papers.arxiv_1508_02570.seqThroughput`, `Papers.arxiv_1508_02570.avgSeqThroughput`,
  `Papers.arxiv_1508_02570.avgSubsetThroughput`, `Papers.arxiv_1508_02570.avgSchemeThroughput`:
  individual sequence throughput `1 - G(X, U) / v` (Definition 3.3, Equation (6),
  `main.tex:395-407`) and average `w`-throughput measures (from v1), together with
  `avgSchemeThroughput_eq_avg_avgSeqThroughput`.
* `Papers.arxiv_1508_02570.worstSeqThroughput`,
  `Papers.arxiv_1508_02570.worstSubsetThroughput`,
  `Papers.arxiv_1508_02570.worstSchemeThroughput`: worst-case `w`-throughput measures
  (Definitions 3.4–3.6, Equations (7) and (9), `main.tex:417-459`), order characterizations,
  `worstSchemeThroughput_le_worstSeqThroughput` (Lemma 3.7, `main.tex:466-469`),
  `one_sub_mul_maxSetCorr_div_le_worstSchemeThroughput` (Lemma 3.8, Equation (10),
  `main.tex:497-503`), `one_sub_mul_maxSetCorr_div_le_worstSeqThroughput` (`main.tex:511-512`),
  `worstSchemeThroughput_eq_sInf_worstSeqThroughput`, and
  `worstSchemeThroughput_le_avgSchemeThroughput`.

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 354–513): Section 3.1,
  Definition 3.1 (Equation (5), `main.tex:354-365`), Lemma 3.2 (`main.tex:373-377`),
  Definitions 3.3–3.6 (Equations (6), (7), (9), `main.tex:395-459`), Lemma 3.7
  (`main.tex:466-469`), and Lemma 3.8 (Equation (10), `main.tex:497-512`).

## Formalization notes

* `hammingGroupCorr` formalizes the prose definition of Definition 3.1 (`main.tex:358-359`),
  counting distinct time slots `t : Fin v` with `∃ Y ∈ U, X t = Y t` rather than the literal
  symbol-comprehension notation `{x_t | ...}` in Equation (5) (`main.tex:361-363`).
* `avgSeqThroughput`, `avgSubsetThroughput`, `avgSchemeThroughput`, and their comparison lemmas
  correspond to average `w`-throughput definitions present in the earlier `v1` preprint revision
  and are retained alongside the `v2` results.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1508_02570

/-! ### Hamming Group Correlation and Unjammed Throughput -/

/-- Definition 3.1, Equation (5) (`main.tex:354-365`): Hamming group correlation `G(X, U)`, the
number of time slots `t : Fin v` at which sequence `X` uses the same frequency channel as at least
one interfering sequence `Y ∈ U`. -/
def hammingGroupCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) : ℕ :=
  (Finset.univ.filter fun t : Fin v ↦ ∃ Y ∈ U, X t = Y t).card

theorem hammingGroupCorr_def {v : ℕ} {F : Type*} [DecidableEq F] :
    hammingGroupCorr (v := v) (F := F) =
      fun X U ↦ (Finset.univ.filter fun t : Fin v ↦ ∃ Y ∈ U, X t = Y t).card := by rfl

theorem hammingGroupCorr_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    hammingGroupCorr X U =
      (Finset.univ.filter fun t : Fin v ↦ ∃ Y ∈ U, X t = Y t).card := by rfl

@[simp]
theorem hammingGroupCorr_empty {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    hammingGroupCorr X ∅ = 0 := by
  simp [hammingGroupCorr]

/-- Against a singleton coalition `{Y}`, Hamming group correlation equals `v - hammingDist X Y`. -/
theorem hammingGroupCorr_singleton {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    hammingGroupCorr X {Y} = v - hammingDist X Y := by
  rw [← periodicHammingCorr_zero]
  simp [hammingGroupCorr, periodicHammingCorr_apply]

/-- Hamming group correlation is monotone in the interfering coalition `U`. -/
theorem hammingGroupCorr_mono {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F)
    {U₁ U₂ : Finset (Fin v → F)} (h : U₁ ⊆ U₂) :
    hammingGroupCorr X U₁ ≤ hammingGroupCorr X U₂ := by
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  rcases ht with ⟨Y, hY, htY⟩
  exact ⟨Y, h hY, htY⟩

/-- Hamming group correlation never exceeds the session length `v`. -/
theorem hammingGroupCorr_le_length {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    hammingGroupCorr X U ≤ v := by
  calc
    hammingGroupCorr X U ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_filter_le _ _
    _ = v := by simp

/-- Hamming group correlation vanishes if and only if `X` avoids all channels of `U` at every slot.
-/
theorem hammingGroupCorr_eq_zero_iff {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    hammingGroupCorr X U = 0 ↔ ∀ t : Fin v, ∀ Y ∈ U, X t ≠ Y t := by
  simp [hammingGroupCorr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Whenever `X ∈ U`, `hammingGroupCorr X U` equals the full session length `v`. -/
theorem hammingGroupCorr_eq_length_of_mem {v : ℕ} {F : Type*} [DecidableEq F]
    {X : Fin v → F} {U : Finset (Fin v → F)} (hX : X ∈ U) :
    hammingGroupCorr X U = v := by
  have hfilt : (Finset.univ.filter fun t : Fin v ↦ ∃ Y ∈ U, X t = Y t) = Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨X, hX, rfl⟩
  simp [hammingGroupCorr, hfilt]

/-- Subadditivity of `hammingGroupCorr` with respect to coalition union. -/
theorem hammingGroupCorr_union_le {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U₁ U₂ : Finset (Fin v → F)) :
    hammingGroupCorr X (U₁ ∪ U₂) ≤ hammingGroupCorr X U₁ + hammingGroupCorr X U₂ := by
  have hsub :
      (Finset.univ.filter fun t : Fin v ↦ ∃ Y ∈ U₁ ∪ U₂, X t = Y t) ⊆
        (Finset.univ.filter fun t : Fin v ↦ ∃ Y ∈ U₁, X t = Y t) ∪
          (Finset.univ.filter fun t : Fin v ↦ ∃ Y ∈ U₂, X t = Y t) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
    rcases ht with ⟨Y, hY | hY, hXY⟩
    · exact Or.inl ⟨Y, hY, hXY⟩
    · exact Or.inr ⟨Y, hY, hXY⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Lemma 3.2 (`main.tex:373-377`): for any `X ∈ S` and `U ⊆ S.erase X` of size `w`, the Hamming
group correlation satisfies `G(X, U) ≤ w * H_m(S)`. -/
theorem hammingGroupCorr_le_mul_maxSetCorr {v w : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {X : Fin v → F} {U : Finset (Fin v → F)}
    (hX : X ∈ S) (hU : U ⊆ S.erase X) (hUw : U.card = w) :
    hammingGroupCorr X U ≤ w * maxSetCorr S := by
  have hfilter :
      Finset.univ.filter (fun t : Fin v ↦ ∃ Y ∈ U, X t = Y t) =
        U.biUnion (fun Y ↦ Finset.univ.filter fun t : Fin v ↦ X t = Y t) := by
    ext t
    simp
  have hle_sum :
      hammingGroupCorr X U ≤ ∑ Y ∈ U, periodicHammingCorr X Y 0 := by
    rw [hammingGroupCorr_apply, hfilter]
    refine le_trans Finset.card_biUnion_le ?_
    refine Finset.sum_le_sum fun Y _ ↦ ?_
    simp [periodicHammingCorr_apply]
  have hterm : ∀ Y ∈ U, periodicHammingCorr X Y 0 ≤ maxSetCorr S := by
    intro Y hYU
    have hY_erase : Y ∈ S.erase X := hU hYU
    have hY : Y ∈ S := (Finset.mem_erase.mp hY_erase).2
    have hXY : X ≠ Y := (Finset.mem_erase.mp hY_erase).1.symm
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · have := periodicHammingCorr_le_length X Y 0
      omega
    · exact le_trans (periodicHammingCorr_le_maxCrossCorr X Y hv)
        (maxCrossCorr_le_maxSetCorr hX hY hXY)
  calc
    hammingGroupCorr X U ≤ ∑ Y ∈ U, periodicHammingCorr X Y 0 := hle_sum
    _ ≤ ∑ _Y ∈ U, maxSetCorr S := Finset.sum_le_sum hterm
    _ = w * maxSetCorr S := by simp [hUw]

/-- Definition 3.3, Equation (6) (`main.tex:395-407`): rate of successful transmission
`ρ_w(X, U) = 1 - G(X, U) / v` of sequence `X` in the presence of interfering sequences `U`. -/
noncomputable def seqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) : ℝ :=
  1 - (hammingGroupCorr X U : ℝ) / v

theorem seqThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] :
    seqThroughput (v := v) (F := F) = fun X U ↦ 1 - (hammingGroupCorr X U : ℝ) / v := by rfl

theorem seqThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    seqThroughput X U = 1 - (hammingGroupCorr X U : ℝ) / v := by rfl

@[simp]
theorem seqThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    seqThroughput X ∅ = 1 := by
  simp [seqThroughput]

/-- Sequence throughput is always nonnegative. -/
theorem zero_le_seqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    0 ≤ seqThroughput X U := by
  rw [seqThroughput_apply]
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · have hle : (hammingGroupCorr X U : ℝ) ≤ v := by exact_mod_cast hammingGroupCorr_le_length X U
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    have hdiv : (hammingGroupCorr X U : ℝ) / v ≤ 1 := (div_le_one hv').mpr hle
    linarith

/-- Sequence throughput never exceeds `1`. -/
theorem seqThroughput_le_one {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    seqThroughput X U ≤ 1 := by
  rw [seqThroughput_apply]
  have hnonneg : (0 : ℝ) ≤ (hammingGroupCorr X U : ℝ) / v := by positivity
  linarith

/-- For `1 ≤ v`, sequence throughput equals `1` if and only if `hammingGroupCorr X U = 0`. -/
theorem seqThroughput_eq_one_iff {v : ℕ} {F : Type*} [DecidableEq F]
    (hv : 1 ≤ v) (X : Fin v → F) (U : Finset (Fin v → F)) :
    seqThroughput X U = 1 ↔ hammingGroupCorr X U = 0 := by
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
  rw [seqThroughput_apply, sub_eq_self, div_eq_zero_iff]
  simp [hv0]

/-- Sequence throughput is antitone in the interfering coalition `U`. -/
theorem seqThroughput_anti {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F)
    {U₁ U₂ : Finset (Fin v → F)} (h : U₁ ⊆ U₂) :
    seqThroughput X U₂ ≤ seqThroughput X U₁ := by
  rw [seqThroughput_apply, seqThroughput_apply]
  have hle : (hammingGroupCorr X U₁ : ℝ) ≤ hammingGroupCorr X U₂ := by
    exact_mod_cast hammingGroupCorr_mono X h
  have hdiv : (hammingGroupCorr X U₁ : ℝ) / v ≤ (hammingGroupCorr X U₂ : ℝ) / v :=
    div_le_div_of_nonneg_right hle (by positivity)
  linarith

/-- For `1 ≤ v`, `α < seqThroughput X U` holds if and only if `G(X, U) < (1 - α) * v`. -/
theorem lt_seqThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    (hv : 1 ≤ v) (X : Fin v → F) (U : Finset (Fin v → F)) {α : ℝ} :
    α < seqThroughput X U ↔ (hammingGroupCorr X U : ℝ) < (1 - α) * v := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [seqThroughput_apply, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hv']

/-- Average `w`-throughput of a sequence `X` across `w`-subsets of `S.erase X`. -/
noncomputable def avgSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S : Finset (Fin v → F)) : ℝ :=
  (1 / ((S.card - 1).choose w : ℝ)) * ∑ U ∈ (S.erase X).powersetCard w, seqThroughput X U

theorem avgSeqThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    avgSeqThroughput (v := v) (F := F) w =
      fun X S ↦
        (1 / ((S.card - 1).choose w : ℝ)) *
          ∑ U ∈ (S.erase X).powersetCard w, seqThroughput X U := by rfl

theorem avgSeqThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S : Finset (Fin v → F)) :
    avgSeqThroughput w X S =
      (1 / ((S.card - 1).choose w : ℝ)) *
        ∑ U ∈ (S.erase X).powersetCard w, seqThroughput X U := by rfl

/-- Average `w`-throughput across active sequences in a `(w + 1)`-subset `V`. -/
noncomputable def avgSubsetThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (V : Finset (Fin v → F)) : ℝ :=
  (1 / (w + 1 : ℝ)) * ∑ X ∈ V, seqThroughput X (V.erase X)

theorem avgSubsetThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    avgSubsetThroughput (v := v) (F := F) w =
      fun V ↦ (1 / (w + 1 : ℝ)) * ∑ X ∈ V, seqThroughput X (V.erase X) := by rfl

theorem avgSubsetThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (V : Finset (Fin v → F)) :
    avgSubsetThroughput w V = (1 / (w + 1 : ℝ)) * ∑ X ∈ V, seqThroughput X (V.erase X) := by rfl

/-- Average `w`-throughput of a frequency hopping scheme `S` over all `(w + 1)`-subsets. -/
noncomputable def avgSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S : Finset (Fin v → F)) : ℝ :=
  (1 / (S.card.choose (w + 1) : ℝ)) *
    ∑ V ∈ S.powersetCard (w + 1), avgSubsetThroughput w V

theorem avgSchemeThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    avgSchemeThroughput (v := v) (F := F) w =
      fun S ↦ (1 / (S.card.choose (w + 1) : ℝ)) *
        ∑ V ∈ S.powersetCard (w + 1), avgSubsetThroughput w V := by rfl

theorem avgSchemeThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S : Finset (Fin v → F)) :
    avgSchemeThroughput w S =
      (1 / (S.card.choose (w + 1) : ℝ)) *
        ∑ V ∈ S.powersetCard (w + 1), avgSubsetThroughput w V := by rfl

/-- Definition 3.4, Equation (7) (`main.tex:417-424`): worst-case `w`-throughput `ρ̂_w(X, S)` of a
sequence `X` over `w`-subsets of `S.erase X`. -/
noncomputable def worstSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S : Finset (Fin v → F)) : ℝ :=
  sInf (seqThroughput X '' ((S.erase X).powersetCard w : Set (Finset (Fin v → F))))

theorem worstSeqThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    worstSeqThroughput (v := v) (F := F) w =
      fun X S ↦
        sInf (seqThroughput X '' ((S.erase X).powersetCard w : Set (Finset (Fin v → F)))) := by
  rfl

theorem worstSeqThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S : Finset (Fin v → F)) :
    worstSeqThroughput w X S =
      sInf (seqThroughput X '' ((S.erase X).powersetCard w : Set (Finset (Fin v → F)))) := by rfl

/-- Definition 3.5 (`main.tex:433-445`): worst-case `w`-throughput `ρ̂_w(V)` among active sequences
in a subset `V`. -/
noncomputable def worstSubsetThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (V : Finset (Fin v → F)) : ℝ :=
  sInf ((fun X ↦ seqThroughput X (V.erase X)) '' (V : Set (Fin v → F)))

theorem worstSubsetThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] :
    worstSubsetThroughput (v := v) (F := F) =
      fun (V : Finset (Fin v → F)) ↦
        sInf ((fun X ↦ seqThroughput X (V.erase X)) '' (V : Set (Fin v → F))) := by rfl

theorem worstSubsetThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (V : Finset (Fin v → F)) :
    worstSubsetThroughput V =
      sInf ((fun X ↦ seqThroughput X (V.erase X)) '' (V : Set (Fin v → F))) := by rfl

/-- Definition 3.6, Equation (9) (`main.tex:449-459`): worst-case `w`-throughput `ρ̂_w(S)` of a
frequency hopping scheme `S` over all `(w + 1)`-subsets. -/
noncomputable def worstSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S : Finset (Fin v → F)) : ℝ :=
  sInf (worstSubsetThroughput '' (S.powersetCard (w + 1) : Set (Finset (Fin v → F))))

theorem worstSchemeThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    worstSchemeThroughput (v := v) (F := F) w =
      fun (S : Finset (Fin v → F)) ↦
        sInf (worstSubsetThroughput '' (S.powersetCard (w + 1) : Set (Finset (Fin v → F)))) := by
  rfl

theorem worstSchemeThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S : Finset (Fin v → F)) :
    worstSchemeThroughput w S =
      sInf (worstSubsetThroughput '' (S.powersetCard (w + 1) : Set (Finset (Fin v → F)))) := by
  rfl

/-! ### Combinatorial Helpers for Finite Infima and Subset Bijections -/

private lemma exists_eq_csInf_image {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    ∃ x₀ ∈ s, sInf (f '' (s : Set α)) = f x₀ ∧ ∀ x ∈ s, f x₀ ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ := s.exists_min_image f hs
  refine ⟨x₀, hx₀, le_antisymm ?_ ?_, hmin⟩
  · exact csInf_le (s.finite_toSet.image f).bddBelow ⟨x₀, hx₀, rfl⟩
  · exact le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx)

private lemma le_csInf_image_iff {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} :
    c ≤ sInf (f '' (s : Set α)) ↔ ∀ x ∈ s, c ≤ f x := by
  obtain ⟨x₀, hx₀, heq, hmin⟩ := exists_eq_csInf_image hs f
  rw [heq]
  exact ⟨fun hc x hx ↦ le_trans hc (hmin x hx), fun h ↦ h x₀ hx₀⟩

private lemma lt_csInf_image_iff {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} :
    c < sInf (f '' (s : Set α)) ↔ ∀ x ∈ s, c < f x := by
  obtain ⟨x₀, hx₀, heq, hmin⟩ := exists_eq_csInf_image hs f
  rw [heq]
  exact ⟨fun hc x hx ↦ lt_of_lt_of_le hc (hmin x hx), fun h ↦ h x₀ hx₀⟩

private lemma csInf_image_lt_iff {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} :
    sInf (f '' (s : Set α)) < c ↔ ∃ x ∈ s, f x < c := by
  obtain ⟨x₀, hx₀, heq, hmin⟩ := exists_eq_csInf_image hs f
  rw [heq]
  exact ⟨fun hc ↦ ⟨x₀, hx₀, hc⟩, fun ⟨x, hx, hxc⟩ ↦ lt_of_le_of_lt (hmin x hx) hxc⟩

private lemma forall_powersetCard_succ_iff {α : Type*} [DecidableEq α]
    {S : Finset α} {w : ℕ} (P : α → Finset α → Prop) :
    (∀ V ∈ S.powersetCard (w + 1), ∀ X ∈ V, P X (V.erase X)) ↔
      (∀ U ∈ S.powersetCard w, ∀ X ∈ S \ U, P X U) := by
  constructor
  · intro h U hU X hX
    rw [Finset.mem_powersetCard] at hU
    rw [Finset.mem_sdiff] at hX
    have hins : insert X U ∈ S.powersetCard (w + 1) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset hX.1 hU.1, by rw [Finset.card_insert_of_notMem hX.2, hU.2]⟩
    have hP := h (insert X U) hins X (Finset.mem_insert_self X U)
    rwa [Finset.erase_insert hX.2] at hP
  · intro h V hV X hX
    rw [Finset.mem_powersetCard] at hV
    have hU : V.erase X ∈ S.powersetCard w := by
      rw [Finset.mem_powersetCard]
      exact ⟨le_trans (Finset.erase_subset X V) hV.1,
        by rw [Finset.card_erase_of_mem hX, hV.2]; omega⟩
    have hX' : X ∈ S \ V.erase X :=
      Finset.mem_sdiff.mpr ⟨hV.1 hX, Finset.notMem_erase X V⟩
    exact h (V.erase X) hU X hX'

private lemma forall_erase_powersetCard_iff {α : Type*} [DecidableEq α]
    {S : Finset α} {w : ℕ} (P : α → Finset α → Prop) :
    (∀ X ∈ S, ∀ U ∈ (S.erase X).powersetCard w, P X U) ↔
      (∀ U ∈ S.powersetCard w, ∀ X ∈ S \ U, P X U) := by
  constructor
  · intro h U hU X hX
    rw [Finset.mem_powersetCard] at hU
    rw [Finset.mem_sdiff] at hX
    have hUe : U ∈ (S.erase X).powersetCard w := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_erase.mpr ⟨hU.1, hX.2⟩, hU.2⟩
    exact h X hX.1 U hUe
  · intro h X hX U hU
    rw [Finset.mem_powersetCard] at hU
    have hUS : U ∈ S.powersetCard w := by
      rw [Finset.mem_powersetCard]
      exact ⟨le_trans hU.1 (Finset.erase_subset X S), hU.2⟩
    have hXU : X ∈ S \ U :=
      Finset.mem_sdiff.mpr ⟨hX, (Finset.subset_erase.mp hU.1).2⟩
    exact h U hUS X hXU

private lemma sum_powersetCard_succ_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (w : ℕ) (g : α → Finset α → ℝ) :
    ∑ V ∈ S.powersetCard (w + 1), ∑ X ∈ V, g X (V.erase X) =
      ∑ X ∈ S, ∑ U ∈ (S.erase X).powersetCard w, g X U := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
    exact ⟨hp.1.1 hp.2, Finset.erase_subset_erase p.2 hp.1.1,
      by rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases p₁ with ⟨V₁, X₁⟩
    rcases p₂ with ⟨V₂, X₂⟩
    dsimp at heq
    rcases heq with ⟨rfl, hEqErase⟩
    have herase : V₁.erase X₁ = V₂.erase X₁ := eq_of_heq hEqErase
    simp only [Finset.mem_sigma] at hp₁ hp₂
    have hV : V₁ = V₂ := by
      rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, herase]
    subst hV
    rfl
  · intro q hq
    rcases q with ⟨X, U⟩
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    have hxU : X ∉ U := (Finset.subset_erase.mp hq.2.1).2
    have hUS : U ⊆ S := le_trans hq.2.1 (Finset.erase_subset X S)
    refine ⟨⟨insert X U, X⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hq.1 hUS,
        by rw [Finset.card_insert_of_notMem hxU, hq.2.2]⟩, Finset.mem_insert_self X U⟩
    · simp [Finset.erase_insert hxU]
  · intro p _
    rfl

/-! ### Essential API for Unjammed Worst-Case and Average Throughputs -/

/-- Lower-bound characterization of `worstSeqThroughput w X S` when `X ∈ S` and `w < S.card`. -/
theorem le_worstSeqThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {X : Fin v → F} {S : Finset (Fin v → F)}
    (hX : X ∈ S) (hw : w < S.card) {c : ℝ} :
    c ≤ worstSeqThroughput w X S ↔
      ∀ U ∈ (S.erase X).powersetCard w, c ≤ seqThroughput X U := by
  have hne : ((S.erase X).powersetCard w).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem hX]
    omega
  rw [worstSeqThroughput_apply]
  exact le_csInf_image_iff hne (seqThroughput X)

/-- Strict lower-bound characterization of `worstSeqThroughput w X S`. -/
theorem lt_worstSeqThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {X : Fin v → F} {S : Finset (Fin v → F)}
    (hX : X ∈ S) (hw : w < S.card) {α : ℝ} :
    α < worstSeqThroughput w X S ↔
      ∀ U ∈ (S.erase X).powersetCard w, α < seqThroughput X U := by
  have hne : ((S.erase X).powersetCard w).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem hX]
    omega
  rw [worstSeqThroughput_apply]
  exact lt_csInf_image_iff hne (seqThroughput X)

/-- Lower-bound characterization of `worstSubsetThroughput V` for nonempty `V`. -/
theorem le_worstSubsetThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {V : Finset (Fin v → F)} (hV : V.Nonempty) {c : ℝ} :
    c ≤ worstSubsetThroughput V ↔ ∀ X ∈ V, c ≤ seqThroughput X (V.erase X) := by
  rw [worstSubsetThroughput_apply]
  exact le_csInf_image_iff hV (fun X ↦ seqThroughput X (V.erase X))

/-- Strict lower-bound characterization of `worstSubsetThroughput V` for nonempty `V`. -/
theorem lt_worstSubsetThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {V : Finset (Fin v → F)} (hV : V.Nonempty) {α : ℝ} :
    α < worstSubsetThroughput V ↔ ∀ X ∈ V, α < seqThroughput X (V.erase X) := by
  rw [worstSubsetThroughput_apply]
  exact lt_csInf_image_iff hV (fun X ↦ seqThroughput X (V.erase X))

/-- Strict upper-bound characterization of `worstSubsetThroughput V` for nonempty `V`. -/
theorem worstSubsetThroughput_lt_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {V : Finset (Fin v → F)} (hV : V.Nonempty) {α : ℝ} :
    worstSubsetThroughput V < α ↔ ∃ X ∈ V, seqThroughput X (V.erase X) < α := by
  rw [worstSubsetThroughput_apply]
  exact csInf_image_lt_iff hV (fun X ↦ seqThroughput X (V.erase X))

/-- Lower-bound characterization of `worstSchemeThroughput w S` over `(w + 1)`-subsets. -/
theorem le_worstSchemeThroughput_iff_powersetCard_succ {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) {c : ℝ} :
    c ≤ worstSchemeThroughput w S ↔
      ∀ V ∈ S.powersetCard (w + 1), c ≤ worstSubsetThroughput V := by
  have hne : (S.powersetCard (w + 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by omega)
  rw [worstSchemeThroughput_apply]
  exact le_csInf_image_iff hne worstSubsetThroughput

/-- Lower-bound characterization of `worstSchemeThroughput w S` over `w`-coalitions `U` and
outside sequences `X ∈ S \ U`. -/
theorem le_worstSchemeThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) {c : ℝ} :
    c ≤ worstSchemeThroughput w S ↔
      ∀ U ∈ S.powersetCard w, ∀ X ∈ S \ U, c ≤ seqThroughput X U := by
  rw [le_worstSchemeThroughput_iff_powersetCard_succ hw]
  trans (∀ V ∈ S.powersetCard (w + 1), ∀ X ∈ V, c ≤ seqThroughput X (V.erase X))
  · refine forall₂_congr fun V hV ↦ ?_
    have hVne : V.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hV).2]; omega)
    exact le_worstSubsetThroughput_iff hVne
  · exact forall_powersetCard_succ_iff (fun X U ↦ c ≤ seqThroughput X U)

/-- Strict lower-bound characterization of `worstSchemeThroughput w S`. -/
theorem lt_worstSchemeThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) {α : ℝ} :
    α < worstSchemeThroughput w S ↔
      ∀ U ⊆ S, U.card = w → ∀ X ∈ S, X ∉ U → α < seqThroughput X U := by
  have hne : (S.powersetCard (w + 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by omega)
  rw [worstSchemeThroughput_apply, lt_csInf_image_iff hne]
  trans (∀ V ∈ S.powersetCard (w + 1), ∀ X ∈ V, α < seqThroughput X (V.erase X))
  · refine forall₂_congr fun V hV ↦ ?_
    have hVne : V.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hV).2]; omega)
    exact lt_worstSubsetThroughput_iff hVne
  · rw [forall_powersetCard_succ_iff (fun X U ↦ α < seqThroughput X U)]
    constructor
    · intro h U hUS hUcard X hXS hXU
      exact h U (Finset.mem_powersetCard.mpr ⟨hUS, hUcard⟩) X (Finset.mem_sdiff.mpr ⟨hXS, hXU⟩)
    · intro h U hU X hX
      rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hUcard⟩
      rcases Finset.mem_sdiff.mp hX with ⟨hXS, hXU⟩
      exact h U hUS hUcard X hXS hXU

/-- The scheme worst-case `w`-throughput equals the minimum of `worstSeqThroughput w X S` over
`X ∈ S`. -/
theorem worstSchemeThroughput_eq_sInf_worstSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) :
    worstSchemeThroughput w S =
      sInf ((fun X ↦ worstSeqThroughput w X S) '' (S : Set (Fin v → F))) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hiff : ∀ c : ℝ,
      c ≤ worstSchemeThroughput w S ↔
        c ≤ sInf ((fun X ↦ worstSeqThroughput w X S) '' (S : Set (Fin v → F))) := by
    intro c
    rw [le_worstSchemeThroughput_iff hw, le_csInf_image_iff hSne]
    trans (∀ X ∈ S, ∀ U ∈ (S.erase X).powersetCard w, c ≤ seqThroughput X U)
    · exact (forall_erase_powersetCard_iff (fun X U ↦ c ≤ seqThroughput X U)).symm
    · exact (forall₂_congr fun X hX ↦ le_worstSeqThroughput_iff hX hw).symm
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Double-counting identity equating the scheme average `w`-throughput with the mean of
`avgSeqThroughput w X S` across all `X ∈ S`. -/
theorem avgSchemeThroughput_eq_avg_avgSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) :
    avgSchemeThroughput w S = (1 / (S.card : ℝ)) * ∑ X ∈ S, avgSeqThroughput w X S := by
  rw [avgSchemeThroughput_apply]
  simp only [avgSubsetThroughput_apply, avgSeqThroughput_apply, ← Finset.mul_sum]
  rw [sum_powersetCard_succ_sum S w seqThroughput]
  have hk1 : 1 ≤ S.card := by omega
  have hchoose_nat :
      S.card * (S.card - 1).choose w = S.card.choose (w + 1) * (w + 1) := by
    have h := Nat.add_one_mul_choose_eq (S.card - 1) w
    have hsub : S.card - 1 + 1 = S.card := by omega
    rw [hsub] at h
    linarith
  have hchoose :
      (S.card : ℝ) * ((S.card - 1).choose w : ℝ) =
        (S.card.choose (w + 1) : ℝ) * (w + 1 : ℝ) := by
    exact_mod_cast hchoose_nat
  have hk_ne : (S.card : ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  have hc1_ne : ((S.card - 1).choose w : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hc2_ne : (S.card.choose (w + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hw1_ne : (w + 1 : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  field_simp
  linarith

/-- Worst-case `w`-throughput never exceeds average `w`-throughput when `w < S.card`. -/
theorem worstSchemeThroughput_le_avgSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) :
    worstSchemeThroughput w S ≤ avgSchemeThroughput w S := by
  rw [avgSchemeThroughput_apply]
  have hsub_le : ∀ V ∈ S.powersetCard (w + 1),
      worstSchemeThroughput w S ≤ avgSubsetThroughput w V := by
    intro V hV
    have hVcard : V.card = w + 1 := (Finset.mem_powersetCard.mp hV).2
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    have hleV : worstSchemeThroughput w S ≤ worstSubsetThroughput V :=
      (le_worstSchemeThroughput_iff_powersetCard_succ hw).mp le_rfl V hV
    have hX : ∀ X ∈ V, worstSchemeThroughput w S ≤ seqThroughput X (V.erase X) :=
      (le_worstSubsetThroughput_iff hVne).mp hleV
    have hsum : (w + 1 : ℝ) * worstSchemeThroughput w S ≤
        ∑ X ∈ V, seqThroughput X (V.erase X) := by
      calc
        (w + 1 : ℝ) * worstSchemeThroughput w S
          = ∑ _X ∈ V, worstSchemeThroughput w S := by
              rw [Finset.sum_const, hVcard, nsmul_eq_mul]
              push_cast
              ring
        _ ≤ ∑ X ∈ V, seqThroughput X (V.erase X) := Finset.sum_le_sum hX
    rw [avgSubsetThroughput_apply]
    have hw1 : (0 : ℝ) < w + 1 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hw1, mul_comm]
    exact hsum
  have hcard : (S.powersetCard (w + 1)).card = S.card.choose (w + 1) :=
    Finset.card_powersetCard (w + 1) S
  have hc_pos : (0 : ℝ) < (S.card.choose (w + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hsum :
      (S.card.choose (w + 1) : ℝ) * worstSchemeThroughput w S ≤
        ∑ V ∈ S.powersetCard (w + 1), avgSubsetThroughput w V := by
    calc
      (S.card.choose (w + 1) : ℝ) * worstSchemeThroughput w S
        = ∑ _V ∈ S.powersetCard (w + 1), worstSchemeThroughput w S := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ V ∈ S.powersetCard (w + 1), avgSubsetThroughput w V := Finset.sum_le_sum hsub_le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
  exact hsum

/-- Worst-case `w`-throughput is nonnegative whenever `w < S.card`. -/
theorem zero_le_worstSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) :
    0 ≤ worstSchemeThroughput w S :=
  (le_worstSchemeThroughput_iff hw).mpr fun U _ X _ ↦ zero_le_seqThroughput X U

/-- Worst-case `w`-throughput never exceeds `1` whenever `w < S.card`. -/
theorem worstSchemeThroughput_le_one {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) :
    worstSchemeThroughput w S ≤ 1 := by
  obtain ⟨V, hV⟩ := (Finset.powersetCard_nonempty (n := w + 1) (s := S)).mpr (by omega)
  have hVcard : V.card = w + 1 := (Finset.mem_powersetCard.mp hV).2
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hU : V.erase X ∈ S.powersetCard w := by
    rw [Finset.mem_powersetCard]
    exact ⟨le_trans (Finset.erase_subset X V) (Finset.mem_powersetCard.mp hV).1,
      by rw [Finset.card_erase_of_mem hX, hVcard]; omega⟩
  have hXV : X ∈ S \ V.erase X :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_powersetCard.mp hV).1 hX, Finset.notMem_erase X V⟩
  exact le_trans ((le_worstSchemeThroughput_iff hw).mp le_rfl (V.erase X) hU X hXV)
    (seqThroughput_le_one X (V.erase X))

/-- Lemma 3.7 (`main.tex:466-469`): for any `X ∈ S` and `w < S.card`, the scheme worst-case
`w`-throughput never exceeds the sequence worst-case `w`-throughput `worstSeqThroughput w X S`. -/
theorem worstSchemeThroughput_le_worstSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) {X : Fin v → F} (hX : X ∈ S) :
    worstSchemeThroughput w S ≤ worstSeqThroughput w X S := by
  rw [le_worstSeqThroughput_iff hX hw]
  intro U hU
  rcases Finset.mem_powersetCard.mp hU with ⟨hU_sub, hU_card⟩
  have hUS : U ⊆ S := le_trans hU_sub (Finset.erase_subset X S)
  have hXU : X ∉ U := fun h ↦ (Finset.mem_erase.mp (hU_sub h)).1 rfl
  have hmem : U ∈ S.powersetCard w := Finset.mem_powersetCard.mpr ⟨hUS, hU_card⟩
  have hdiff : X ∈ S \ U := Finset.mem_sdiff.mpr ⟨hX, hXU⟩
  exact (le_worstSchemeThroughput_iff hw).mp le_rfl U hmem X hdiff

/-- Lemma 3.8, Equation (10) (`main.tex:497-503`): lower bound on scheme worst-case `w`-throughput
in terms of the maximum periodic Hamming correlation `H_m(S)`: `1 - w * H_m(S) / v ≤ ρ̂_w(S)`. -/
theorem one_sub_mul_maxSetCorr_div_le_worstSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) :
    1 - (w : ℝ) * (maxSetCorr S : ℝ) / v ≤ worstSchemeThroughput w S := by
  rw [le_worstSchemeThroughput_iff hw]
  intro U hU X hX
  rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hU_card⟩
  rcases Finset.mem_sdiff.mp hX with ⟨hXS, hXU⟩
  have hU_erase : U ⊆ S.erase X := by
    intro Y hY
    exact Finset.mem_erase.mpr ⟨fun hYX ↦ hXU (hYX ▸ hY), hUS hY⟩
  have hle : hammingGroupCorr X U ≤ w * maxSetCorr S :=
    hammingGroupCorr_le_mul_maxSetCorr hXS hU_erase hU_card
  have hle_real : (hammingGroupCorr X U : ℝ) ≤ (w : ℝ) * (maxSetCorr S : ℝ) := by
    exact_mod_cast hle
  rw [seqThroughput_apply]
  have hv_nonneg : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hdiv : (hammingGroupCorr X U : ℝ) / v ≤ (w : ℝ) * (maxSetCorr S : ℝ) / v :=
    div_le_div_of_nonneg_right hle_real hv_nonneg
  linarith

/-- Remark following Lemma 3.8 (`main.tex:511-512`): lower bound on sequence worst-case
`w`-throughput `1 - w * H_m(S) / v ≤ ρ̂_w(X, S)` for any `X ∈ S` and `w < S.card`. -/
theorem one_sub_mul_maxSetCorr_div_le_worstSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) {X : Fin v → F} (hX : X ∈ S) :
    1 - (w : ℝ) * (maxSetCorr S : ℝ) / v ≤ worstSeqThroughput w X S :=
  le_trans (one_sub_mul_maxSetCorr_div_le_worstSchemeThroughput hw)
    (worstSchemeThroughput_le_worstSeqThroughput hw hX)

end Papers.arxiv_1508_02570
