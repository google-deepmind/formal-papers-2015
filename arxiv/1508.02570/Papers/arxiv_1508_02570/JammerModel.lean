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

public import Papers.arxiv_1508_02570.Throughput
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Jammer Model and Jammed Throughput Measures

This module formalizes `(θ₁, θ₂)`-adaptive jammers, broadband (both general and contiguous-channel)
and constant jammers, and the individual, subset, and scheme-level worst-case and average
`(w, J)`-throughput measures in the simultaneous presence of mutual interference and adversarial
jamming.

## Main declarations

* `Papers.arxiv_1508_02570.IsAdaptiveJammer`, `Papers.arxiv_1508_02570.IsBroadbandJammer`,
  `Papers.arxiv_1508_02570.IsContiguousBroadbandJammer`, `Papers.arxiv_1508_02570.IsConstantJammer`,
  `Papers.arxiv_1508_02570.isAdaptiveJammer_and_isConstantJammer_singleton`,
  `Papers.arxiv_1508_02570.exists_isBroadbandJammer_and_isConstantJammer`,
  `Papers.arxiv_1508_02570.exists_isContiguousBroadbandJammer_and_isConstantJammer`: adaptive,
  broadband, and constant jammer models (`main.tex:516-591`) with concrete singleton and broadband
  witnesses.
* `Papers.arxiv_1508_02570.jammedSeqThroughput`,
  `Papers.arxiv_1508_02570.avgJammedSeqThroughput`,
  `Papers.arxiv_1508_02570.avgJammedSubsetThroughput`,
  `Papers.arxiv_1508_02570.avgJammedSchemeThroughput`,
  `Papers.arxiv_1508_02570.worstJammedSeqThroughput`,
  `Papers.arxiv_1508_02570.worstJammedSubsetThroughput`,
  `Papers.arxiv_1508_02570.worstJammedSchemeThroughput`: `(w, J)`-jammed throughput measures
  (Definition 3.9, Equation (11), `main.tex:544-555`, and Table 1, `main.tex:562-572`), reduction
  to unjammed throughput at `J = ∅`, antitonicity in `J`, and collapse to `0` when an active
  sequence belongs to `J`.

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 515–591): Section 3.2,
  `(θ₁, θ₂)`-adaptive jammer (`main.tex:516-542`), Definition 3.9 (Equation (11),
  `main.tex:544-555`), Table 1 (`main.tex:562-572`), and broadband / constant jammer
  specializations (`main.tex:583-591`).

## Formalization notes

* `IsBroadbandJammer` captures the multi-channel rate constraint `1 < θ₂ * m` over an arbitrary
  unordered `Fintype F`, while `IsContiguousBroadbandJammer` captures the contiguous/neighbouring
  channel interval requirement (`main.tex:584-587`) over an indexed frequency library `Fin m`.
* `avgJammedSeqThroughput`, `avgJammedSubsetThroughput`, and `avgJammedSchemeThroughput` reflect
  average jammed throughput counterparts from the earlier `v1` preprint revision and are retained
  alongside Table 1's worst-case measures.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1508_02570

/-! ### Attacker Model: Adaptive, Broadband, and Constant Jammers -/

/-- Section 3.2 (`main.tex:516-542`): predicate asserting that `J` models the channel-jamming
strategy of a `(θ₁, θ₂)`-adaptive jammer over a frequency library `F` of size `m`, eavesdropping
on `θ₁ * m` channels per time slot and jamming on `θ₂ * m` channels (`J.card : ℝ = θ₂ * m`) with
`0 ≤ θ₁ ≤ 1` and `0 ≤ θ₂ < 1`. -/
def IsAdaptiveJammer (v m : ℕ) (θ₁ θ₂ : ℝ) {F : Type*} [Fintype F]
    (J : Finset (Fin v → F)) : Prop :=
  Fintype.card F = m ∧ 0 ≤ θ₁ ∧ θ₁ ≤ 1 ∧ 0 ≤ θ₂ ∧ θ₂ < 1 ∧ (J.card : ℝ) = θ₂ * m ∧
    ∃ E : Fin v → Finset F, ∀ t : Fin v, ((E t).card : ℝ) = θ₁ * m

theorem isAdaptiveJammer_def (v m : ℕ) (θ₁ θ₂ : ℝ) {F : Type*} [Fintype F]
    (J : Finset (Fin v → F)) :
    IsAdaptiveJammer v m θ₁ θ₂ J =
      (Fintype.card F = m ∧ 0 ≤ θ₁ ∧ θ₁ ≤ 1 ∧ 0 ≤ θ₂ ∧ θ₂ < 1 ∧ (J.card : ℝ) = θ₂ * m ∧
        ∃ E : Fin v → Finset F, ∀ t : Fin v, ((E t).card : ℝ) = θ₁ * m) := by
  rfl

@[simp]
theorem isAdaptiveJammer_iff {v m : ℕ} {θ₁ θ₂ : ℝ} {F : Type*} [Fintype F]
    {J : Finset (Fin v → F)} :
    IsAdaptiveJammer v m θ₁ θ₂ J ↔
      Fintype.card F = m ∧ 0 ≤ θ₁ ∧ θ₁ ≤ 1 ∧ 0 ≤ θ₂ ∧ θ₂ < 1 ∧ (J.card : ℝ) = θ₂ * m ∧
        ∃ E : Fin v → Finset F, ∀ t : Fin v, ((E t).card : ℝ) = θ₁ * m := by rfl

/-- Section 3.2 (`main.tex:583-587`): predicate asserting that `J` is a broadband
`(θ₁, θ₂)`-adaptive jammer jamming strictly more than one frequency channel per slot
(`1 < θ₂ * m`). -/
def IsBroadbandJammer (v m : ℕ) (θ₁ θ₂ : ℝ) {F : Type*} [Fintype F]
    (J : Finset (Fin v → F)) : Prop :=
  IsAdaptiveJammer v m θ₁ θ₂ J ∧ 1 < θ₂ * m

theorem isBroadbandJammer_def (v m : ℕ) (θ₁ θ₂ : ℝ) {F : Type*} [Fintype F]
    (J : Finset (Fin v → F)) :
    IsBroadbandJammer v m θ₁ θ₂ J = (IsAdaptiveJammer v m θ₁ θ₂ J ∧ 1 < θ₂ * m) := by rfl

@[simp]
theorem isBroadbandJammer_iff {v m : ℕ} {θ₁ θ₂ : ℝ} {F : Type*} [Fintype F]
    {J : Finset (Fin v → F)} :
    IsBroadbandJammer v m θ₁ θ₂ J ↔ IsAdaptiveJammer v m θ₁ θ₂ J ∧ 1 < θ₂ * m := by rfl

/-- Section 3.2 (`main.tex:584-587`): contiguous-channel broadband `(θ₁, θ₂)`-adaptive jammer over
the indexed frequency library `Fin m`, requiring `1 < θ₂ * m` and that at every time slot `t` the
jammed channel indices form a contiguous interval `[a, a + |(J.image (· t))|)`. -/
def IsContiguousBroadbandJammer (v m : ℕ) (θ₁ θ₂ : ℝ) (J : Finset (Fin v → Fin m)) : Prop :=
  IsBroadbandJammer v m θ₁ θ₂ J ∧
    ∀ t : Fin v, ∃ a : ℕ, (J.image fun Y ↦ (Y t).1) = Finset.Ico a (a + J.card)

theorem isContiguousBroadbandJammer_def (v m : ℕ) (θ₁ θ₂ : ℝ) (J : Finset (Fin v → Fin m)) :
    IsContiguousBroadbandJammer v m θ₁ θ₂ J =
      (IsBroadbandJammer v m θ₁ θ₂ J ∧
        ∀ t : Fin v, ∃ a : ℕ, (J.image fun Y ↦ (Y t).1) = Finset.Ico a (a + J.card)) := by
  rfl

/-- Section 3.2 (`main.tex:587-591`): predicate asserting that `J` is a constant jammer, i.e.,
every jamming sequence `Y ∈ J` stays on a single fixed frequency channel across all time slots. -/
def IsConstantJammer {v : ℕ} {F : Type*} (J : Finset (Fin v → F)) : Prop :=
  ∀ Y ∈ J, ∃ f : F, ∀ t : Fin v, Y t = f

theorem isConstantJammer_def {v : ℕ} {F : Type*} (J : Finset (Fin v → F)) :
    IsConstantJammer J = (∀ Y ∈ J, ∃ f : F, ∀ t : Fin v, Y t = f) := by rfl

@[simp]
theorem isConstantJammer_iff {v : ℕ} {F : Type*} {J : Finset (Fin v → F)} :
    IsConstantJammer J ↔ ∀ Y ∈ J, ∃ f : F, ∀ t : Fin v, Y t = f := by rfl

/-- The empty set of jamming sequences is vacuously a constant jammer. -/
theorem isConstantJammer_empty {v : ℕ} {F : Type*} :
    IsConstantJammer (∅ : Finset (Fin v → F)) := by
  simp

/-- Any subset of a constant jammer is a constant jammer. -/
theorem IsConstantJammer.mono {v : ℕ} {F : Type*} {J₁ J₂ : Finset (Fin v → F)}
    (h : J₁ ⊆ J₂) (hJ₂ : IsConstantJammer J₂) : IsConstantJammer J₁ :=
  fun Y hY ↦ hJ₂ Y (h hY)

/-- A single-channel constant jammer `{fun _ ↦ f}` over an alphabet `F` of size `m ≥ 2` is an
instance of a `(1 / m, 1 / m)`-adaptive jammer (and `(0, 1 / m)`-adaptive jammer) satisfying
`IsConstantJammer`. -/
theorem isAdaptiveJammer_and_isConstantJammer_singleton {v m : ℕ}
    {F : Type*} [Fintype F] (hF : Fintype.card F = m) (hm : 2 ≤ m) (f : F) :
    IsAdaptiveJammer v m (1 / (m : ℝ)) (1 / (m : ℝ)) ({fun _ : Fin v ↦ f} : Finset (Fin v → F)) ∧
      IsConstantJammer ({fun _ : Fin v ↦ f} : Finset (Fin v → F)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  refine ⟨⟨hF, by positivity, (div_le_one hm_pos).mpr hm_gt1.le, by positivity,
    (div_lt_one hm_pos).mpr hm_gt1, ?_, ⟨fun _ ↦ {f}, fun _ ↦ ?_⟩⟩, ?_⟩
  · rw [Finset.card_singleton, Nat.cast_one, one_div_mul_cancel hm_pos.ne']
  · rw [Finset.card_singleton, Nat.cast_one, one_div_mul_cancel hm_pos.ne']
  · rw [isConstantJammer_iff]
    intro Y hY
    rw [Finset.mem_singleton.mp hY]
    exact ⟨f, fun _ ↦ rfl⟩

/-- A `(1 / 3, 2 / 3)`-broadband constant jammer exists over `Fin 3` for every `v ≥ 1`. -/
theorem exists_isBroadbandJammer_and_isConstantJammer {v : ℕ} (hv : 1 ≤ v) :
    ∃ (J : Finset (Fin v → Fin 3)),
      IsBroadbandJammer v 3 (1 / 3) (2 / 3) J ∧ IsConstantJammer J := by
  let y₀ : Fin v → Fin 3 := fun _ ↦ 0
  let y₁ : Fin v → Fin 3 := fun _ ↦ 1
  have hne : y₀ ≠ y₁ := fun h ↦ by
    have h0 := congr_fun h ⟨0, hv⟩
    simp [y₀, y₁] at h0
  refine ⟨{y₀, y₁}, ⟨⟨by simp, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    ⟨fun _ ↦ {0}, fun _ ↦ by norm_num⟩⟩, by norm_num⟩, ?_⟩
  · rw [Finset.card_pair hne]
    norm_num
  · intro Y hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl
    · exact ⟨0, fun _ ↦ rfl⟩
    · exact ⟨1, fun _ ↦ rfl⟩

/-- A contiguous-channel `(1 / 3, 2 / 3)`-broadband constant jammer exists over `Fin 3` for every
`v ≥ 1`. -/
theorem exists_isContiguousBroadbandJammer_and_isConstantJammer {v : ℕ} (hv : 1 ≤ v) :
    ∃ (J : Finset (Fin v → Fin 3)),
      IsContiguousBroadbandJammer v 3 (1 / 3) (2 / 3) J ∧ IsConstantJammer J := by
  let y₀ : Fin v → Fin 3 := fun _ ↦ 0
  let y₁ : Fin v → Fin 3 := fun _ ↦ 1
  have hne : y₀ ≠ y₁ := fun h ↦ by
    have h0 := congr_fun h ⟨0, hv⟩
    simp [y₀, y₁] at h0
  refine ⟨{y₀, y₁}, ⟨⟨⟨by simp, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    ⟨fun _ ↦ {0}, fun _ ↦ by norm_num⟩⟩, by norm_num⟩, ?_⟩, ?_⟩
  · rw [Finset.card_pair hne]
    norm_num
  · intro t
    refine ⟨0, ?_⟩
    rw [Finset.card_pair hne]
    ext a
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
      Nat.zero_add, zero_le, true_and]
    constructor
    · rintro ⟨Y, rfl | rfl, rfl⟩ <;> simp [y₀, y₁]
    · intro ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha1 | rfl
      · refine ⟨y₀, Or.inl rfl, ?_⟩
        simp only [y₀, Fin.val_zero]
        omega
      · exact ⟨y₁, Or.inr rfl, by simp [y₁]⟩
  · intro Y hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl
    · exact ⟨0, fun _ ↦ rfl⟩
    · exact ⟨1, fun _ ↦ rfl⟩

/-! ### Jammed Throughput Measures and API -/

/-- Definition 3.9, Equation (11) (`main.tex:544-555`): the `(w, J)`-throughput
`ρ_{w, J}(X, U) = 1 - G(X, U ∪ J) / v` of sequence `X` in the simultaneous presence of interfering
sequences `U` and jamming sequences `J`. -/
noncomputable def jammedSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U J : Finset (Fin v → F)) : ℝ :=
  1 - (hammingGroupCorr X (U ∪ J) : ℝ) / v

theorem jammedSeqThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] :
    jammedSeqThroughput (v := v) (F := F) =
      fun X U J ↦ 1 - (hammingGroupCorr X (U ∪ J) : ℝ) / v := by rfl

theorem jammedSeqThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U J : Finset (Fin v → F)) :
    jammedSeqThroughput X U J = 1 - (hammingGroupCorr X (U ∪ J) : ℝ) / v := by rfl

/-- `jammedSeqThroughput X U J` equals `seqThroughput X (U ∪ J)`. -/
theorem jammedSeqThroughput_eq_seqThroughput_union {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U J : Finset (Fin v → F)) :
    jammedSeqThroughput X U J = seqThroughput X (U ∪ J) := by
  rw [jammedSeqThroughput_apply, seqThroughput_apply]

@[simp]
theorem jammedSeqThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    jammedSeqThroughput X U ∅ = seqThroughput X U := by
  simp [jammedSeqThroughput_eq_seqThroughput_union]

/-- Jammed sequence throughput is nonnegative. -/
theorem zero_le_jammedSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U J : Finset (Fin v → F)) :
    0 ≤ jammedSeqThroughput X U J := by
  rw [jammedSeqThroughput_eq_seqThroughput_union]
  exact zero_le_seqThroughput X (U ∪ J)

/-- Jamming can only reduce or preserve individual sequence throughput. -/
theorem jammedSeqThroughput_le_seqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U J : Finset (Fin v → F)) :
    jammedSeqThroughput X U J ≤ seqThroughput X U := by
  rw [jammedSeqThroughput_eq_seqThroughput_union]
  exact seqThroughput_anti X Finset.subset_union_left

/-- Jammed sequence throughput is antitone in the jammer set `J`. -/
theorem jammedSeqThroughput_anti_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) {J₁ J₂ : Finset (Fin v → F)} (h : J₁ ⊆ J₂) :
    jammedSeqThroughput X U J₂ ≤ jammedSeqThroughput X U J₁ := by
  rw [jammedSeqThroughput_eq_seqThroughput_union, jammedSeqThroughput_eq_seqThroughput_union]
  exact seqThroughput_anti X (Finset.union_subset_union_right h)

/-- If a sequence `X` is directly jammed (`X ∈ J`) and `1 ≤ v`, its jammed sequence throughput is
`0`. -/
theorem jammedSeqThroughput_eq_zero_of_mem_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    (hv : 1 ≤ v) {X : Fin v → F} (U : Finset (Fin v → F)) {J : Finset (Fin v → F)}
    (hX : X ∈ J) :
    jammedSeqThroughput X U J = 0 := by
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
  rw [jammedSeqThroughput_apply, hammingGroupCorr_eq_length_of_mem (Finset.mem_union_right U hX),
    div_self hv0, sub_self]

/-- Average `(w, J)`-throughput of sequence `X` across `w`-subsets of `S.erase X`. -/
noncomputable def avgJammedSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S J : Finset (Fin v → F)) : ℝ :=
  (1 / ((S.card - 1).choose w : ℝ)) *
    ∑ U ∈ (S.erase X).powersetCard w, jammedSeqThroughput X U J

theorem avgJammedSeqThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    avgJammedSeqThroughput (v := v) (F := F) w =
      fun X S J ↦ (1 / ((S.card - 1).choose w : ℝ)) *
        ∑ U ∈ (S.erase X).powersetCard w, jammedSeqThroughput X U J := by rfl

theorem avgJammedSeqThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S J : Finset (Fin v → F)) :
    avgJammedSeqThroughput w X S J =
      (1 / ((S.card - 1).choose w : ℝ)) *
        ∑ U ∈ (S.erase X).powersetCard w, jammedSeqThroughput X U J := by rfl

/-- Average `(w, J)`-throughput across active sequences in a `(w + 1)`-subset `V`. -/
noncomputable def avgJammedSubsetThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (V J : Finset (Fin v → F)) : ℝ :=
  (1 / (w + 1 : ℝ)) * ∑ X ∈ V, jammedSeqThroughput X (V.erase X) J

theorem avgJammedSubsetThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    avgJammedSubsetThroughput (v := v) (F := F) w =
      fun V J ↦ (1 / (w + 1 : ℝ)) * ∑ X ∈ V, jammedSeqThroughput X (V.erase X) J := by rfl

theorem avgJammedSubsetThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (V J : Finset (Fin v → F)) :
    avgJammedSubsetThroughput w V J =
      (1 / (w + 1 : ℝ)) * ∑ X ∈ V, jammedSeqThroughput X (V.erase X) J := by rfl

/-- Average `(w, J)`-throughput of scheme `S` over all `(w + 1)`-subsets. -/
noncomputable def avgJammedSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S J : Finset (Fin v → F)) : ℝ :=
  (1 / (S.card.choose (w + 1) : ℝ)) *
    ∑ V ∈ S.powersetCard (w + 1), avgJammedSubsetThroughput w V J

theorem avgJammedSchemeThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    avgJammedSchemeThroughput (v := v) (F := F) w =
      fun S J ↦ (1 / (S.card.choose (w + 1) : ℝ)) *
        ∑ V ∈ S.powersetCard (w + 1), avgJammedSubsetThroughput w V J := by rfl

theorem avgJammedSchemeThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S J : Finset (Fin v → F)) :
    avgJammedSchemeThroughput w S J =
      (1 / (S.card.choose (w + 1) : ℝ)) *
        ∑ V ∈ S.powersetCard (w + 1), avgJammedSubsetThroughput w V J := by rfl

/-- Table 1 (`main.tex:562-572`): worst-case `(w, J)`-throughput `ρ̂_{w, J}(X, S)` of sequence
`X` over `w`-subsets of `S.erase X`. -/
noncomputable def worstJammedSeqThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S J : Finset (Fin v → F)) : ℝ :=
  sInf ((fun U ↦ jammedSeqThroughput X U J) ''
    ((S.erase X).powersetCard w : Set (Finset (Fin v → F))))

theorem worstJammedSeqThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    worstJammedSeqThroughput (v := v) (F := F) w =
      fun X S J ↦
        sInf ((fun U ↦ jammedSeqThroughput X U J) ''
          ((S.erase X).powersetCard w : Set (Finset (Fin v → F)))) := by rfl

theorem worstJammedSeqThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S J : Finset (Fin v → F)) :
    worstJammedSeqThroughput w X S J =
      sInf ((fun U ↦ jammedSeqThroughput X U J) ''
        ((S.erase X).powersetCard w : Set (Finset (Fin v → F)))) := by rfl

/-- Table 1 (`main.tex:562-572`): worst-case `(w, J)`-throughput `ρ̂_{w, J}(V)` among active
sequences in a subset `V`. -/
noncomputable def worstJammedSubsetThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (V J : Finset (Fin v → F)) : ℝ :=
  sInf ((fun X ↦ jammedSeqThroughput X (V.erase X) J) '' (V : Set (Fin v → F)))

theorem worstJammedSubsetThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] :
    worstJammedSubsetThroughput (v := v) (F := F) =
      fun (V J : Finset (Fin v → F)) ↦
        sInf ((fun X ↦ jammedSeqThroughput X (V.erase X) J) '' (V : Set (Fin v → F))) := by rfl

theorem worstJammedSubsetThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (V J : Finset (Fin v → F)) :
    worstJammedSubsetThroughput V J =
      sInf ((fun X ↦ jammedSeqThroughput X (V.erase X) J) '' (V : Set (Fin v → F))) := by rfl

/-- Table 1 (`main.tex:562-572`): worst-case `(w, J)`-throughput `ρ̂_{w, J}(S)` of scheme `S` over
all `(w + 1)`-subsets. -/
noncomputable def worstJammedSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S J : Finset (Fin v → F)) : ℝ :=
  sInf ((fun V ↦ worstJammedSubsetThroughput V J) ''
    (S.powersetCard (w + 1) : Set (Finset (Fin v → F))))

theorem worstJammedSchemeThroughput_def {v : ℕ} {F : Type*} [DecidableEq F] (w : ℕ) :
    worstJammedSchemeThroughput (v := v) (F := F) w =
      fun (S J : Finset (Fin v → F)) ↦
        sInf ((fun V ↦ worstJammedSubsetThroughput V J) ''
          (S.powersetCard (w + 1) : Set (Finset (Fin v → F)))) := by rfl

theorem worstJammedSchemeThroughput_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S J : Finset (Fin v → F)) :
    worstJammedSchemeThroughput w S J =
      sInf ((fun V ↦ worstJammedSubsetThroughput V J) ''
        (S.powersetCard (w + 1) : Set (Finset (Fin v → F)))) := by rfl

@[simp]
theorem avgJammedSeqThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S : Finset (Fin v → F)) :
    avgJammedSeqThroughput w X S ∅ = avgSeqThroughput w X S := by
  simp [avgJammedSeqThroughput, avgSeqThroughput_apply]

@[simp]
theorem avgJammedSubsetThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (V : Finset (Fin v → F)) :
    avgJammedSubsetThroughput w V ∅ = avgSubsetThroughput w V := by
  simp [avgJammedSubsetThroughput, avgSubsetThroughput_apply]

@[simp]
theorem avgJammedSchemeThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S : Finset (Fin v → F)) :
    avgJammedSchemeThroughput w S ∅ = avgSchemeThroughput w S := by
  simp [avgJammedSchemeThroughput, avgSchemeThroughput_apply]

@[simp]
theorem worstJammedSeqThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S : Finset (Fin v → F)) :
    worstJammedSeqThroughput w X S ∅ = worstSeqThroughput w X S := by
  simp [worstJammedSeqThroughput, worstSeqThroughput_apply]

@[simp]
theorem worstJammedSubsetThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F]
    (V : Finset (Fin v → F)) :
    worstJammedSubsetThroughput V ∅ = worstSubsetThroughput V := by
  simp [worstJammedSubsetThroughput, worstSubsetThroughput_apply]

@[simp]
theorem worstJammedSchemeThroughput_empty {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S : Finset (Fin v → F)) :
    worstJammedSchemeThroughput w S ∅ = worstSchemeThroughput w S := by
  simp [worstJammedSchemeThroughput, worstSchemeThroughput_apply]

private lemma exists_eq_csInf_image_jam {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    ∃ x₀ ∈ s, sInf (f '' (s : Set α)) = f x₀ ∧ ∀ x ∈ s, f x₀ ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ := s.exists_min_image f hs
  refine ⟨x₀, hx₀, le_antisymm ?_ ?_, hmin⟩
  · exact csInf_le (s.finite_toSet.image f).bddBelow ⟨x₀, hx₀, rfl⟩
  · exact le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx)

private lemma le_csInf_image_iff_jam {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} :
    c ≤ sInf (f '' (s : Set α)) ↔ ∀ x ∈ s, c ≤ f x := by
  obtain ⟨x₀, hx₀, heq, hmin⟩ := exists_eq_csInf_image_jam hs f
  rw [heq]
  exact ⟨fun hc x hx ↦ le_trans hc (hmin x hx), fun h ↦ h x₀ hx₀⟩

private lemma lt_csInf_image_iff_jam {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} :
    c < sInf (f '' (s : Set α)) ↔ ∀ x ∈ s, c < f x := by
  obtain ⟨x₀, hx₀, heq, hmin⟩ := exists_eq_csInf_image_jam hs f
  rw [heq]
  exact ⟨fun hc x hx ↦ lt_of_lt_of_le hc (hmin x hx), fun h ↦ h x₀ hx₀⟩

private lemma csInf_image_mono_jam {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} (hfg : ∀ x ∈ s, f x ≤ g x) :
    sInf (f '' (s : Set α)) ≤ sInf (g '' (s : Set α)) :=
  (le_csInf_image_iff_jam hs g).mpr fun x hx ↦
    le_trans ((le_csInf_image_iff_jam hs f).mp le_rfl x hx) (hfg x hx)

private lemma forall_powersetCard_succ_iff_jam {α : Type*} [DecidableEq α]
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

/-- Lower-bound characterization of `worstJammedSubsetThroughput V J` for nonempty `V`. -/
theorem le_worstJammedSubsetThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {V : Finset (Fin v → F)} (hV : V.Nonempty) (J : Finset (Fin v → F)) {c : ℝ} :
    c ≤ worstJammedSubsetThroughput V J ↔
      ∀ X ∈ V, c ≤ jammedSeqThroughput X (V.erase X) J := by
  rw [worstJammedSubsetThroughput_apply]
  exact le_csInf_image_iff_jam hV (fun X ↦ jammedSeqThroughput X (V.erase X) J)

/-- Lower-bound characterization of `worstJammedSchemeThroughput w S J` when `w < S.card`. -/
theorem le_worstJammedSchemeThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) (J : Finset (Fin v → F)) {c : ℝ} :
    c ≤ worstJammedSchemeThroughput w S J ↔
      ∀ U ∈ S.powersetCard w, ∀ X ∈ S \ U, c ≤ jammedSeqThroughput X U J := by
  have hne : (S.powersetCard (w + 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by omega)
  rw [worstJammedSchemeThroughput_apply, le_csInf_image_iff_jam hne]
  trans (∀ V ∈ S.powersetCard (w + 1), ∀ X ∈ V, c ≤ jammedSeqThroughput X (V.erase X) J)
  · refine forall₂_congr fun V hV ↦ ?_
    have hVne : V.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hV).2]; omega)
    exact le_worstJammedSubsetThroughput_iff hVne J
  · exact forall_powersetCard_succ_iff_jam (fun X U ↦ c ≤ jammedSeqThroughput X U J)

/-- Strict lower-bound characterization of `worstJammedSchemeThroughput w S J`. -/
theorem lt_worstJammedSchemeThroughput_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) (J : Finset (Fin v → F)) {α : ℝ} :
    α < worstJammedSchemeThroughput w S J ↔
      ∀ U ⊆ S, U.card = w → ∀ X ∈ S, X ∉ U → α < jammedSeqThroughput X U J := by
  have hne : (S.powersetCard (w + 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by omega)
  rw [worstJammedSchemeThroughput_apply, lt_csInf_image_iff_jam hne]
  trans (∀ V ∈ S.powersetCard (w + 1), ∀ X ∈ V, α < jammedSeqThroughput X (V.erase X) J)
  · refine forall₂_congr fun V hV ↦ ?_
    have hVne : V.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hV).2]; omega)
    rw [worstJammedSubsetThroughput_apply]
    exact lt_csInf_image_iff_jam hVne (fun X ↦ jammedSeqThroughput X (V.erase X) J)
  · rw [forall_powersetCard_succ_iff_jam (fun X U ↦ α < jammedSeqThroughput X U J)]
    constructor
    · intro h U hUS hUcard X hXS hXU
      exact h U (Finset.mem_powersetCard.mpr ⟨hUS, hUcard⟩) X (Finset.mem_sdiff.mpr ⟨hXS, hXU⟩)
    · intro h U hU X hX
      rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hUcard⟩
      rcases Finset.mem_sdiff.mp hX with ⟨hXS, hXU⟩
      exact h U hUS hUcard X hXS hXU

/-- `avgJammedSeqThroughput` is antitone in the jammer set `J`. -/
theorem avgJammedSeqThroughput_anti_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (X : Fin v → F) (S : Finset (Fin v → F))
    {J₁ J₂ : Finset (Fin v → F)} (h : J₁ ⊆ J₂) :
    avgJammedSeqThroughput w X S J₂ ≤ avgJammedSeqThroughput w X S J₁ := by
  rw [avgJammedSeqThroughput_apply, avgJammedSeqThroughput_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun U _ ↦ jammedSeqThroughput_anti_jammer X U h) (by positivity)

/-- `avgJammedSubsetThroughput` is antitone in the jammer set `J`. -/
theorem avgJammedSubsetThroughput_anti_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (V : Finset (Fin v → F)) {J₁ J₂ : Finset (Fin v → F)} (h : J₁ ⊆ J₂) :
    avgJammedSubsetThroughput w V J₂ ≤ avgJammedSubsetThroughput w V J₁ := by
  rw [avgJammedSubsetThroughput_apply, avgJammedSubsetThroughput_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X _ ↦ jammedSeqThroughput_anti_jammer X (V.erase X) h) (by positivity)

/-- `avgJammedSchemeThroughput` is antitone in the jammer set `J`. -/
theorem avgJammedSchemeThroughput_anti_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    (w : ℕ) (S : Finset (Fin v → F)) {J₁ J₂ : Finset (Fin v → F)} (h : J₁ ⊆ J₂) :
    avgJammedSchemeThroughput w S J₂ ≤ avgJammedSchemeThroughput w S J₁ := by
  rw [avgJammedSchemeThroughput_apply, avgJammedSchemeThroughput_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun V _ ↦ avgJammedSubsetThroughput_anti_jammer w V h) (by positivity)

/-- `worstJammedSeqThroughput` is antitone in the jammer set `J`. -/
theorem worstJammedSeqThroughput_anti_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {X : Fin v → F} {S : Finset (Fin v → F)}
    (hX : X ∈ S) (hw : w < S.card) {J₁ J₂ : Finset (Fin v → F)} (h : J₁ ⊆ J₂) :
    worstJammedSeqThroughput w X S J₂ ≤ worstJammedSeqThroughput w X S J₁ := by
  have hne : ((S.erase X).powersetCard w).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem hX]
    omega
  rw [worstJammedSeqThroughput_apply, worstJammedSeqThroughput_apply]
  exact csInf_image_mono_jam hne fun U _ ↦ jammedSeqThroughput_anti_jammer X U h

/-- `worstJammedSubsetThroughput` is antitone in the jammer set `J`. -/
theorem worstJammedSubsetThroughput_anti_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    {V : Finset (Fin v → F)} (hV : V.Nonempty)
    {J₁ J₂ : Finset (Fin v → F)} (h : J₁ ⊆ J₂) :
    worstJammedSubsetThroughput V J₂ ≤ worstJammedSubsetThroughput V J₁ := by
  rw [worstJammedSubsetThroughput_apply, worstJammedSubsetThroughput_apply]
  exact csInf_image_mono_jam hV fun X _ ↦ jammedSeqThroughput_anti_jammer X (V.erase X) h

/-- `worstJammedSchemeThroughput` is antitone in the jammer set `J`. -/
theorem worstJammedSchemeThroughput_anti_jammer {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card)
    {J₁ J₂ : Finset (Fin v → F)} (h : J₁ ⊆ J₂) :
    worstJammedSchemeThroughput w S J₂ ≤ worstJammedSchemeThroughput w S J₁ := by
  have hne : (S.powersetCard (w + 1)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by omega)
  rw [worstJammedSchemeThroughput_apply, worstJammedSchemeThroughput_apply]
  exact csInf_image_mono_jam hne fun V hV ↦
    worstJammedSubsetThroughput_anti_jammer
      (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hV).2]; omega)) h

/-- Jamming never increases the scheme worst-case `w`-throughput. -/
theorem worstJammedSchemeThroughput_le_worstSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) (J : Finset (Fin v → F)) :
    worstJammedSchemeThroughput w S J ≤ worstSchemeThroughput w S := by
  simpa using worstJammedSchemeThroughput_anti_jammer hw (Finset.empty_subset J)

/-- Jammed scheme worst-case `w`-throughput is nonnegative whenever `w < S.card`. -/
theorem zero_le_worstJammedSchemeThroughput {v : ℕ} {F : Type*} [DecidableEq F]
    {w : ℕ} {S : Finset (Fin v → F)} (hw : w < S.card) (J : Finset (Fin v → F)) :
    0 ≤ worstJammedSchemeThroughput w S J :=
  (le_worstJammedSchemeThroughput_iff hw J).mpr fun U _ X _ ↦ zero_le_jammedSeqThroughput X U J

/-- If any sequence `X ∈ S` is jammed (`X ∈ J`) and `1 ≤ v`, `w < S.card`, the scheme's worst-case
`(w, J)`-throughput collapses to `0`. -/
theorem worstJammedSchemeThroughput_eq_zero_of_mem {v : ℕ} {F : Type*} [DecidableEq F]
    (hv : 1 ≤ v) {w : ℕ} {S J : Finset (Fin v → F)} (hw : w < S.card)
    {X : Fin v → F} (hXS : X ∈ S) (hXJ : X ∈ J) :
    worstJammedSchemeThroughput w S J = 0 := by
  apply le_antisymm _ (zero_le_worstJammedSchemeThroughput hw J)
  have hne : ((S.erase X).powersetCard w).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem hXS]
    omega
  obtain ⟨U, hU⟩ := hne
  rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
  have hUS : U ∈ S.powersetCard w :=
    Finset.mem_powersetCard.mpr ⟨le_trans hUsub (Finset.erase_subset X S), hUcard⟩
  have hXSU : X ∈ S \ U :=
    Finset.mem_sdiff.mpr ⟨hXS, (Finset.subset_erase.mp hUsub).2⟩
  have hle := (le_worstJammedSchemeThroughput_iff hw J).mp le_rfl U hUS X hXSU
  rwa [jammedSeqThroughput_eq_zero_of_mem_jammer hv U hXJ] at hle

end Papers.arxiv_1508_02570
