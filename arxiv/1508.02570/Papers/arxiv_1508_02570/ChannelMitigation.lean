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

public import PaperLib.InformationTheory.Coding.OrthogonalArrayMDS
public import Papers.arxiv_1508_02570.JammerModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Jamming Mitigation Strategies and Orthogonal Array / MDS Equivalence

This module formalizes channel multiplicities, the three jamming mitigation strategies (`M1`, `M2`,
`M3`), the uniform-coalition channel guessing probability (Equation (13)), Definition 4.7
orthogonal arrays (`OA_μ(k, v, m, t')`), the equivalence between index-`1` orthogonal arrays and
`(v, m ^ t', m; v - t' + 1)`-MDS frequency hopping schemes, and consecutive time-slot prefix
multiplicities.

## Main declarations

* `Papers.arxiv_1508_02570.channelMultiplicity`, `Papers.arxiv_1508_02570.MitigationM1`,
  `Papers.arxiv_1508_02570.jammer_reduces_throughput_zero_of_active_eq_scheme`:
  per-slot channel multiplicities, active-channel bounds, mitigation strategy `M1` (`active ⊂ S`,
  `main.tex:744`), and collapse of jammed throughput to `0` when `active = S` (`main.tex:737-740`).
* `Papers.arxiv_1508_02570.activeChannelProb`,
  `Papers.arxiv_1508_02570.card_powersetCard_filter_channel_active`,
  `Papers.arxiv_1508_02570.prob_channel_active_eq_activeChannelProb`,
  `Papers.arxiv_1508_02570.activeChannelProb_mono`,
  `Papers.arxiv_1508_02570.MitigationM2`,
  `Papers.arxiv_1508_02570.activeChannelProb_const_of_mitigationM2`:
  exact uniform-coalition channel activity probability (Equation (13), `main.tex:755-757`),
  maximum-multiplicity optimality (`main.tex:759-763`), mitigation strategy `M2`
  (`main.tex:769-773`), and constant guessing probability across all slots and channels.
* `Papers.arxiv_1508_02570.transitionMultiplicity`, `Papers.arxiv_1508_02570.MitigationM3`,
  `Papers.arxiv_1508_02570.mitigationM2_of_isOrthogonalArray`,
  `Papers.arxiv_1508_02570.mitigationM3_of_isOrthogonalArray`,
  `Papers.arxiv_1508_02570.isOrthogonalArray_pred_of_isOrthogonalArray`,
  `Papers.arxiv_1508_02570.card_eq_mul_pow_of_isOrthogonalArray`,
  `Papers.arxiv_1508_02570.matrix_isOrthogonalArray_one_iff_isFHSCode_mds`,
  `Papers.arxiv_1508_02570.isFHSCode_mds_of_matrix_isOrthogonalArray_one`,
  `Papers.arxiv_1508_02570.isOrthogonalArray_one_iff_isFHSCode_mds`,
  `Papers.arxiv_1508_02570.card_filter_prefix_eq_pow_of_isFHSCode_mds`,
  `Papers.arxiv_1508_02570.exists_isFHSCode_mds_mitigation_witness`:
  consecutive-slot transition multiplicities, mitigation strategy `M3` (`main.tex:780-785`),
  Definition 4.7 orthogonal arrays (`main.tex:793-803`), orthogonal-array / MDS FHS equivalence
  (`main.tex:841-843`), consecutive-slot prefix multiplicities `m ^ (t' - r)`, and joint
  non-vacuity witness over `ZMod 3`.

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 708–845, Section 4.1):
  * Lines 708–745 (`main.tex:708-745`): channel multiplicities, active channels, mitigation `M1`
    (`main.tex:744`), and zero throughput when `active = S` (`main.tex:737-740`).
  * Lines 748–773 (`main.tex:748-773`): Equation (13) (`main.tex:755-757`) active-channel
    guessing probability, maximum-multiplicity optimality, and mitigation `M2` (`main.tex:769-773`).
  * Lines 775–803 (`main.tex:775-803`): mitigation `M3` (`main.tex:780-785`), Definition 4.7
    (`main.tex:793-800`) orthogonal arrays `OA_μ(k, v, m, t')`, strength-reduction `OA_{μm}` and
    size `k = μ * m ^ t'` (`main.tex:802-803`).
  * Lines 841–845 (`main.tex:841-845`): equivalence between `OA_1(m ^ t', v, m, t')` and
    `(v, m ^ t', m; v - t' + 1)`-MDS codes and consecutive-slot prefix multiplicities.

## Formalization notes

None.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1508_02570

/-! ### Channel Multiplicities and Mitigation M1 -/

/-- Multiplicity of frequency channel `f` at time slot `t` across a set of sequences `S`. -/
def channelMultiplicity {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) (t : Fin v) (f : F) : ℕ :=
  (S.filter fun X ↦ X t = f).card

theorem channelMultiplicity_def {v : ℕ} {F : Type*} [DecidableEq F] :
    channelMultiplicity (v := v) (F := F) =
      fun S t f ↦ (S.filter fun X ↦ X t = f).card := by rfl

theorem channelMultiplicity_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) (t : Fin v) (f : F) :
    channelMultiplicity S t f = (S.filter fun X ↦ X t = f).card := by rfl

@[simp]
theorem channelMultiplicity_empty {v : ℕ} {F : Type*} [DecidableEq F] (t : Fin v) (f : F) :
    channelMultiplicity (∅ : Finset (Fin v → F)) t f = 0 := by
  simp [channelMultiplicity]

/-- Active-channel multiplicity is bounded above by full-scheme channel multiplicity whenever
`active ⊆ S`. -/
theorem channelMultiplicity_mono {v : ℕ} {F : Type*} [DecidableEq F]
    {active S : Finset (Fin v → F)} (h : active ⊆ S) (t : Fin v) (f : F) :
    channelMultiplicity active t f ≤ channelMultiplicity S t f := by
  rw [channelMultiplicity_apply, channelMultiplicity_apply]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Summing channel multiplicities at any fixed time slot `t` over all channels in `F` recovers
the number of sequences `S.card`. -/
theorem sum_channelMultiplicity_eq_card {v : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (S : Finset (Fin v → F)) (t : Fin v) :
    ∑ f : F, channelMultiplicity S t f = S.card := by
  simp only [channelMultiplicity_apply]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun X : Fin v → F ↦ X t) (s := S) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- When `w + 1` sequences are active in a session, at most `w + 1` distinct frequency channels
are active at any time slot `t`. -/
theorem card_image_eval_le_card {v : ℕ} {F : Type*} [DecidableEq F]
    {active : Finset (Fin v → F)} {w : ℕ} (hcard : active.card = w + 1) (t : Fin v) :
    (active.image fun X ↦ X t).card ≤ w + 1 :=
  hcard ▸ Finset.card_image_le

/-- Mitigation `M1` (`main.tex:744`): the active session coalition `active` must be a proper
subset of the frequency hopping scheme `S`. -/
def MitigationM1 {v : ℕ} {F : Type*} (active S : Finset (Fin v → F)) : Prop :=
  active ⊂ S

theorem mitigationM1_def {v : ℕ} {F : Type*} (active S : Finset (Fin v → F)) :
    MitigationM1 active S = (active ⊂ S) := by rfl

@[simp]
theorem mitigationM1_iff {v : ℕ} {F : Type*} {active S : Finset (Fin v → F)} :
    MitigationM1 active S ↔ active ⊂ S := by rfl

/-- Failure of jamming resistance when `active = S` (`main.tex:737-740`): jamming any single known
sequence `X ∈ S` forces `X` to be active, reducing its jammed sequence throughput, the active
session's worst-case jammed throughput, and the scheme's worst-case jammed `w`-throughput to `0`.
-/
theorem jammer_reduces_throughput_zero_of_active_eq_scheme {v : ℕ} {F : Type*} [DecidableEq F]
    (hv : 1 ≤ v) {active S : Finset (Fin v → F)} (hactive : active = S)
    {X : Fin v → F} (hX : X ∈ S) :
    X ∈ active ∧
      jammedSeqThroughput X (active.erase X) {X} = 0 ∧
      worstJammedSubsetThroughput active {X} = 0 ∧
      ∀ w < S.card, worstJammedSchemeThroughput w S {X} = 0 := by
  have hXa : X ∈ active := hactive.symm ▸ hX
  have hseq : jammedSeqThroughput X (active.erase X) {X} = 0 :=
    jammedSeqThroughput_eq_zero_of_mem_jammer hv (active.erase X) (Finset.mem_singleton_self X)
  refine ⟨hXa, hseq, ?_, fun w hw ↦
    worstJammedSchemeThroughput_eq_zero_of_mem hv hw hX (Finset.mem_singleton_self X)⟩
  apply le_antisymm
  · rw [worstJammedSubsetThroughput_apply]
    exact le_trans (csInf_le (active.finite_toSet.image _).bddBelow ⟨X, hXa, rfl⟩)
      (le_of_eq hseq)
  · exact (le_worstJammedSubsetThroughput_iff ⟨X, hXa⟩ {X}).mpr
      fun Y _ ↦ zero_le_jammedSeqThroughput Y (active.erase Y) {X}

/-! ### Channel Guessing Probability and Mitigation M2 -/

/-- Equation (13) (`main.tex:755-757`): closed-form probability `1 - C(k - a, w + 1) / C(k, w + 1)`
that a frequency channel of multiplicity `a` is used by at least one sequence in a uniformly chosen
`(w + 1)`-subset of a scheme of size `k`. -/
noncomputable def activeChannelProb (k w a : ℕ) : ℝ :=
  1 - ((k - a).choose (w + 1) : ℝ) / (k.choose (w + 1) : ℝ)

theorem activeChannelProb_def :
    activeChannelProb =
      fun k w a ↦ 1 - ((k - a).choose (w + 1) : ℝ) / (k.choose (w + 1) : ℝ) := by rfl

theorem activeChannelProb_apply (k w a : ℕ) :
    activeChannelProb k w a =
      1 - ((k - a).choose (w + 1) : ℝ) / (k.choose (w + 1) : ℝ) := by rfl

/-- Exact combinatorial count of `(w + 1)`-subsets of `S` in which channel `f` is active at time
slot `t`. -/
theorem card_powersetCard_filter_channel_active {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) (t : Fin v) (f : F) (w : ℕ) :
    ((S.powersetCard (w + 1)).filter fun A ↦ ∃ X ∈ A, X t = f).card =
      S.card.choose (w + 1) - (S.card - channelMultiplicity S t f).choose (w + 1) := by
  let Sno : Finset (Fin v → F) := S.filter fun X ↦ X t ≠ f
  have hcomp :
      ((S.powersetCard (w + 1)).filter fun A ↦ ¬ ∃ X ∈ A, X t = f) =
        Sno.powersetCard (w + 1) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, not_exists, not_and, Sno]
    constructor
    · rintro ⟨⟨hAS, hcard⟩, hno⟩
      exact ⟨fun X hXA ↦ Finset.mem_filter.mpr ⟨hAS hXA, hno X hXA⟩, hcard⟩
    · rintro ⟨hASno, hcard⟩
      refine ⟨⟨fun X hXA ↦ (Finset.mem_filter.mp (hASno hXA)).1, hcard⟩, ?_⟩
      intro X hXA
      exact (Finset.mem_filter.mp (hASno hXA)).2
  have hSno_card : Sno.card = S.card - channelMultiplicity S t f := by
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun X ↦ X t = f)
    rw [channelMultiplicity_apply]
    dsimp [Sno]
    omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S.powersetCard (w + 1)) (fun A ↦ ∃ X ∈ A, X t = f)
  rw [hcomp, Finset.card_powersetCard, Finset.card_powersetCard, hSno_card] at hpart
  have hle : (S.card - channelMultiplicity S t f).choose (w + 1) ≤ S.card.choose (w + 1) :=
    Nat.choose_le_choose (w + 1) (Nat.sub_le _ _)
  omega

/-- Equation (13) (`main.tex:755-757`): over a uniformly random `(w + 1)`-coalition of `S`
(`w < S.card`), the fraction of coalitions using channel `f` at time slot `t` equals
`activeChannelProb S.card w (channelMultiplicity S t f)`. -/
theorem prob_channel_active_eq_activeChannelProb {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {w : ℕ} (hw : w < S.card) (t : Fin v) (f : F) :
    (((S.powersetCard (w + 1)).filter fun A ↦ ∃ X ∈ A, X t = f).card : ℝ) /
        (S.card.choose (w + 1) : ℝ) =
      activeChannelProb S.card w (channelMultiplicity S t f) := by
  have hle : (S.card - channelMultiplicity S t f).choose (w + 1) ≤ S.card.choose (w + 1) :=
    Nat.choose_le_choose (w + 1) (Nat.sub_le _ _)
  have hc_ne : (S.card.choose (w + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  rw [card_powersetCard_filter_channel_active, Nat.cast_sub hle, sub_div, div_self hc_ne,
    activeChannelProb_apply]

/-- `activeChannelProb k w a` is nondecreasing in the channel multiplicity `a`. -/
theorem activeChannelProb_mono (k w : ℕ) {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    activeChannelProb k w a₁ ≤ activeChannelProb k w a₂ := by
  rw [activeChannelProb_apply, activeChannelProb_apply]
  have hle : ((k - a₂).choose (w + 1) : ℝ) ≤ ((k - a₁).choose (w + 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (w + 1) (Nat.sub_le_sub_left ha k)
  have hdiv :
      ((k - a₂).choose (w + 1) : ℝ) / (k.choose (w + 1) : ℝ) ≤
        ((k - a₁).choose (w + 1) : ℝ) / (k.choose (w + 1) : ℝ) :=
    div_le_div_of_nonneg_right hle (by positivity)
  linarith

/-- `activeChannelProb k w a` is nonnegative. -/
theorem zero_le_activeChannelProb (k w a : ℕ) : 0 ≤ activeChannelProb k w a := by
  rw [activeChannelProb_apply]
  rcases lt_or_ge k (w + 1) with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  · have hpos : (0 : ℝ) < (k.choose (w + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hge
    have hle : ((k - a).choose (w + 1) : ℝ) ≤ (k.choose (w + 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (w + 1) (Nat.sub_le k a)
    have hdiv : ((k - a).choose (w + 1) : ℝ) / (k.choose (w + 1) : ℝ) ≤ 1 :=
      (div_le_one hpos).mpr hle
    linarith

/-- `activeChannelProb k w a` never exceeds `1`. -/
theorem activeChannelProb_le_one (k w a : ℕ) : activeChannelProb k w a ≤ 1 := by
  rw [activeChannelProb_apply]
  have hdiv : 0 ≤ ((k - a).choose (w + 1) : ℝ) / (k.choose (w + 1) : ℝ) := by positivity
  linarith

/-- Maximum-multiplicity optimality (`main.tex:759-763`): selecting a channel `i` of maximum
multiplicity at time slot `t` maximizes the channel activity probability over all channels `j : F`.
-/
theorem activeChannelProb_max_of_forall_channelMultiplicity_le {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} (w : ℕ) {t : Fin v} {i : F}
    (hmax : ∀ j : F, channelMultiplicity S t j ≤ channelMultiplicity S t i) (j : F) :
    activeChannelProb S.card w (channelMultiplicity S t j) ≤
      activeChannelProb S.card w (channelMultiplicity S t i) :=
  activeChannelProb_mono S.card w (hmax j)

/-- Mitigation `M2` (`main.tex:769-773`): at every time slot `t`, all frequency channels in `F`
appear with equal multiplicity across `S`. -/
def MitigationM2 {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) : Prop :=
  ∀ (t : Fin v) (f₁ f₂ : F), channelMultiplicity S t f₁ = channelMultiplicity S t f₂

theorem mitigationM2_def {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) :
    MitigationM2 S =
      (∀ (t : Fin v) (f₁ f₂ : F), channelMultiplicity S t f₁ = channelMultiplicity S t f₂) := by
  rfl

@[simp]
theorem mitigationM2_iff {v : ℕ} {F : Type*} [DecidableEq F] {S : Finset (Fin v → F)} :
    MitigationM2 S ↔
      ∀ (t : Fin v) (f₁ f₂ : F), channelMultiplicity S t f₁ = channelMultiplicity S t f₂ := by
  rfl

/-- Under `MitigationM2`, channel multiplicity is constant not only across all channels `f : F`
within a slot, but also across all time slots `t : Fin v`. -/
theorem channelMultiplicity_const_of_mitigationM2 {v : ℕ} {F : Type*} [Finite F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hM2 : MitigationM2 S) (t₁ t₂ : Fin v) (f₁ f₂ : F) :
    channelMultiplicity S t₁ f₁ = channelMultiplicity S t₂ f₂ := by
  let _ := Fintype.ofFinite F
  have hmul : ∀ (t : Fin v) (f : F), Fintype.card F * channelMultiplicity S t f = S.card := by
    intro t f
    calc
      Fintype.card F * channelMultiplicity S t f
        = ∑ _g : F, channelMultiplicity S t f := by simp
      _ = ∑ g : F, channelMultiplicity S t g :=
          Finset.sum_congr rfl fun g _ ↦ hM2 t f g
      _ = S.card := sum_channelMultiplicity_eq_card S t
  have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨f₁⟩
  exact Nat.eq_of_mul_eq_mul_left hpos ((hmul t₁ f₁).trans (hmul t₂ f₂).symm)

/-- Under `MitigationM2`, the active-channel guessing probability is identical across every time
slot `t` and every frequency channel `f`. -/
theorem activeChannelProb_const_of_mitigationM2 {v : ℕ} {F : Type*} [Finite F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hM2 : MitigationM2 S) (w : ℕ) (t₁ t₂ : Fin v) (f₁ f₂ : F) :
    activeChannelProb S.card w (channelMultiplicity S t₁ f₁) =
      activeChannelProb S.card w (channelMultiplicity S t₂ f₂) := by
  rw [channelMultiplicity_const_of_mitigationM2 hM2 t₁ t₂ f₁ f₂]

/-! ### Mitigation M3, Orthogonal Arrays, and Nonlinear MDS Equivalence -/

/-- Joint multiplicity of channels `(f₁, f₂)` at time slots `(t₁, t₂)` across `S`. -/
def transitionMultiplicity {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) (t₁ t₂ : Fin v) (f₁ f₂ : F) : ℕ :=
  (S.filter fun X ↦ X t₁ = f₁ ∧ X t₂ = f₂).card

theorem transitionMultiplicity_def {v : ℕ} {F : Type*} [DecidableEq F] :
    transitionMultiplicity (v := v) (F := F) =
      fun S t₁ t₂ f₁ f₂ ↦ (S.filter fun X ↦ X t₁ = f₁ ∧ X t₂ = f₂).card := by rfl

theorem transitionMultiplicity_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) (t₁ t₂ : Fin v) (f₁ f₂ : F) :
    transitionMultiplicity S t₁ t₂ f₁ f₂ =
      (S.filter fun X ↦ X t₁ = f₁ ∧ X t₂ = f₂).card := by rfl

/-- Mitigation `M3` (`main.tex:780-785`): conditioned on using channel `i` at time slot `t`, all
channels `j` at the next time slot `t + 1` occur with equal multiplicity. -/
def MitigationM3 {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) : Prop :=
  ∀ (t : ℕ) (ht : t + 1 < v) (i j₁ j₂ : F),
    transitionMultiplicity S ⟨t, by omega⟩ ⟨t + 1, ht⟩ i j₁ =
      transitionMultiplicity S ⟨t, by omega⟩ ⟨t + 1, ht⟩ i j₂

theorem mitigationM3_def {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) :
    MitigationM3 S =
      (∀ (t : ℕ) (ht : t + 1 < v) (i j₁ j₂ : F),
        transitionMultiplicity S ⟨t, by omega⟩ ⟨t + 1, ht⟩ i j₁ =
          transitionMultiplicity S ⟨t, by omega⟩ ⟨t + 1, ht⟩ i j₂) := by rfl

@[simp]
theorem mitigationM3_iff {v : ℕ} {F : Type*} [DecidableEq F] {S : Finset (Fin v → F)} :
    MitigationM3 S ↔
      ∀ (t : ℕ) (ht : t + 1 < v) (i j₁ j₂ : F),
        transitionMultiplicity S ⟨t, by omega⟩ ⟨t + 1, ht⟩ i j₁ =
          transitionMultiplicity S ⟨t, by omega⟩ ⟨t + 1, ht⟩ i j₂ := by rfl

/-- Every Definition 4.7 orthogonal array `S` (`main.tex:793-800`) of strength `t' ≥ 1`
(`t' ≤ v`) satisfies `MitigationM2` (`main.tex:787-791`). -/
theorem mitigationM2_of_isOrthogonalArray {v : ℕ} {F : Type*} [Finite F] [DecidableEq F]
    {S : Finset (Fin v → F)} {t' μ : ℕ} (hOA : S.IsOrthogonalArray t' μ)
    (ht1 : 1 ≤ t') (ht : t' ≤ v) :
    MitigationM2 S := by
  let _ := Fintype.ofFinite F
  intro t f₁ f₂
  have ht_fin : t' ≤ Fintype.card (Fin v) := by simpa using ht
  rw [channelMultiplicity_apply, channelMultiplicity_apply,
    hOA.card_filter_eval_eq ht1 ht_fin t f₁, hOA.card_filter_eval_eq ht1 ht_fin t f₂]

/-- Every Definition 4.7 orthogonal array `S` (`main.tex:793-800`) of strength `t' ≥ 2`
(`t' ≤ v`) satisfies `MitigationM3` (`main.tex:787-791`). -/
theorem mitigationM3_of_isOrthogonalArray {v : ℕ} {F : Type*} [Finite F] [DecidableEq F]
    {S : Finset (Fin v → F)} {t' μ : ℕ} (hOA : S.IsOrthogonalArray t' μ)
    (ht2 : 2 ≤ t') (ht : t' ≤ v) :
    MitigationM3 S := by
  let _ := Fintype.ofFinite F
  intro t ht_lt i j₁ j₂
  have ht_fin : t' ≤ Fintype.card (Fin v) := by simpa using ht
  have hne : (⟨t, by omega⟩ : Fin v) ≠ ⟨t + 1, ht_lt⟩ := by
    intro h
    have hv : t = t + 1 := congrArg Fin.val h
    omega
  rw [transitionMultiplicity_apply, transitionMultiplicity_apply,
    hOA.card_filter_eval_pair_eq ht2 ht_fin hne i j₁,
    hOA.card_filter_eval_pair_eq ht2 ht_fin hne i j₂]

/-- Strength reduction (`main.tex:802-803`): any orthogonal array `OA_μ(k, v, m, t')` with
`1 ≤ t' ≤ v` is also an orthogonal array `OA_{μ * m}(k, v, m, t' - 1)`. -/
theorem isOrthogonalArray_pred_of_isOrthogonalArray {v m t' μ : ℕ}
    {F : Type*} [Fintype F]
    {S : Finset (Fin v → F)} (hOA : S.IsOrthogonalArray t' μ)
    (hm_card : Fintype.card F = m) (ht1 : 1 ≤ t') (ht : t' ≤ v) :
    S.IsOrthogonalArray (t' - 1) (μ * m) := by
  have hmono := hOA.mono_strength (u := t' - 1) (Nat.sub_le t' 1) (by simpa using ht)
  have hexp : t' - (t' - 1) = 1 := by omega
  simpa [hm_card, hexp] using hmono

/-- Scheme size identity (`main.tex:802-803`): an orthogonal array `OA_μ(k, v, m, t')` (`t' ≤ v`)
over an `m`-channel alphabet satisfies `k = μ * m ^ t'`. -/
theorem card_eq_mul_pow_of_isOrthogonalArray {v m t' μ : ℕ}
    {F : Type*} [Fintype F]
    {S : Finset (Fin v → F)} (hOA : S.IsOrthogonalArray t' μ)
    (hm_card : Fintype.card F = m) (ht : t' ≤ v) :
    S.card = μ * m ^ t' := by
  simpa [hm_card] using hOA.card_eq (by simpa using ht)

/-- Equivalence (`main.tex:841-843`) between a canonical index-`1` matrix orthogonal array
`OA₁(m ^ t', v, m, t')` (Definition 4.7, `main.tex:793-800`) and the
`(v, m ^ t', m; v - t' + 1)`-MDS frequency hopping code property of its row set
`Finset.univ.image A`. -/
theorem matrix_isOrthogonalArray_one_iff_isFHSCode_mds
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {A : Matrix (Fin (m ^ t')) (Fin v) F}
    (hm_card : Fintype.card F = m) (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v) :
    A.IsOrthogonalArray 1 v m t' ↔
      IsFHSCode v (m ^ t') m (v - t' + 1) (Finset.univ.image A) := by
  have hcoe : ((Finset.univ.image A : Finset (Fin v → F)) : Set (Fin v → F)) = Set.range A := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨r, _, hr⟩
      exact ⟨r, hr⟩
    · rintro ⟨r, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem A (Finset.mem_univ r))
  rw [Matrix.isOrthogonalArray_one_iff_injective_and_hammingMinDist ht1,
    isFHSCode_iff, isFHS_iff, hcoe]
  constructor
  · rintro ⟨_, _, _, _, _, hinj, hd⟩
    refine ⟨⟨hm_card, ?_⟩, by simpa using hd⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨⟨_, hcard⟩, hd⟩
    have hinj : Function.Injective A := by
      have hcard_eq : (Finset.univ.image A).card =
          (Finset.univ : Finset (Fin (m ^ t'))).card := by
        rw [hcard, Finset.card_univ, Fintype.card_fin]
      have hinjOn := Finset.card_image_iff.mp hcard_eq
      intro r₁ r₂ hr
      exact hinjOn (Finset.mem_coe.mpr (Finset.mem_univ r₁))
        (Finset.mem_coe.mpr (Finset.mem_univ r₂)) hr
    refine ⟨Fintype.card_fin v, hm_card, hm, ht, by simp, hinj, ?_⟩
    simpa using hd

/-- A canonical index-`1` matrix orthogonal array `OA₁(m ^ t', v, m, t')` yields a
`(v, m ^ t', m; v - t' + 1)`-MDS frequency hopping code (`main.tex:841-843`). -/
theorem isFHSCode_mds_of_matrix_isOrthogonalArray_one
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {A : Matrix (Fin (m ^ t')) (Fin v) F}
    (hm_card : Fintype.card F = m) (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v)
    (hOA : A.IsOrthogonalArray 1 v m t') :
    IsFHSCode v (m ^ t') m (v - t' + 1) (Finset.univ.image A) :=
  (matrix_isOrthogonalArray_one_iff_isFHSCode_mds hm_card hm ht1 ht).mp hOA

/-- Scheme-level equivalence (`main.tex:841-843`) between an index-`1` orthogonal array
`OA₁(m ^ t', v, m, t')` (Definition 4.7, `main.tex:793-800`) and a
`(v, m ^ t', m; v - t' + 1)`-MDS frequency hopping code. -/
theorem isOrthogonalArray_one_iff_isFHSCode_mds
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hm_card : Fintype.card F = m) (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v) :
    S.IsOrthogonalArray t' 1 ↔ IsFHSCode v (m ^ t') m (v - t' + 1) S := by
  have hα : 2 ≤ Fintype.card F := hm_card ▸ hm
  have ht_fin : t' ≤ Fintype.card (Fin v) := by simpa using ht
  rw [Finset.isOrthogonalArray_one_iff_card_and_hammingMinDist hα ht1 ht_fin,
    isFHSCode_iff, isFHS_iff, hm_card]
  simp [Fintype.card_fin]

/-- Consecutive-slot prefix multiplicity in a `(v, m ^ t', m; v - t' + 1)`-MDS frequency hopping
code: for every `r ≤ t'` and every prefix `u : Fin r → F`, exactly `m ^ (t' - r)` codewords agree
with `u` on the first `r` time slots `0, ..., r - 1`. -/
theorem card_filter_prefix_eq_pow_of_isFHSCode_mds
    {v m t' r : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v) (hr : r ≤ t') (u : Fin r → F) :
    (S.filter fun X ↦ ∀ s : Fin r, X ⟨s.1, by omega⟩ = u s).card = m ^ (t' - r) := by
  have hm_card : Fintype.card F = m := hS.isFHS.card_alphabet
  have hOA : S.IsOrthogonalArray t' 1 :=
    (isOrthogonalArray_one_iff_isFHSCode_mds hm_card hm ht1 ht).mpr hS
  have hOAr : S.IsOrthogonalArray r (m ^ (t' - r)) := by
    simpa [hm_card] using hOA.mono_strength hr (by simpa using ht)
  let emb : Fin r ↪ Fin v := Fin.castLEEmb (by omega)
  have hemb :=
    ((Set.isOrthogonalArray_iff_embedding.mp (Finset.isOrthogonalArray_coe.mp hOAr)) emb u).2
  have hset : ({x ∈ (S : Set (Fin v → F)) | ∀ s : Fin r, x (emb s) = u s} : Set (Fin v → F)) =
      ((S.filter fun X ↦ ∀ s : Fin r, X ⟨s.1, by omega⟩ = u s) : Set (Fin v → F)) := by
    ext X
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, emb, Fin.castLEEmb_apply]
    rfl
  rw [hset, Set.ncard_coe_finset] at hemb
  exact hemb

/-- Specialization of consecutive-slot prefix multiplicity at `r = 1`: in a
`(v, m ^ t', m; v - t' + 1)`-MDS scheme, every channel appears `m ^ (t' - 1)` times at slot `0`.
-/
theorem channelMultiplicity_zero_eq_pow_of_isFHSCode_mds
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v) (f : F) :
    channelMultiplicity S ⟨0, by omega⟩ f = m ^ (t' - 1) := by
  have h := card_filter_prefix_eq_pow_of_isFHSCode_mds hS hm ht1 ht ht1 (fun _ : Fin 1 ↦ f)
  rw [channelMultiplicity_apply]
  convert h using 2
  ext X
  simp [Fin.forall_fin_one]

/-- Specialization of consecutive-slot prefix multiplicity at `r = 2`: in a
`(v, m ^ t', m; v - t' + 1)`-MDS scheme with `2 ≤ t'`, every pair `(f₀, f₁)` on slots `(0, 1)`
occurs `m ^ (t' - 2)` times. -/
theorem transitionMultiplicity_zero_one_eq_pow_of_isFHSCode_mds
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht2 : 2 ≤ t') (ht : t' ≤ v) (f₀ f₁ : F) :
    transitionMultiplicity S ⟨0, by omega⟩ ⟨1, by omega⟩ f₀ f₁ = m ^ (t' - 2) := by
  have h := card_filter_prefix_eq_pow_of_isFHSCode_mds hS hm (by omega) ht ht2 ![f₀, f₁]
  rw [transitionMultiplicity_apply]
  convert h using 2
  ext X
  simp [Fin.forall_fin_two]

/-- Specialization of consecutive-slot prefix multiplicity at `r = t'`: every length-`t'` prefix
on slots `0, ..., t' - 1` uniquely determines a single codeword in `S`. -/
theorem card_filter_full_prefix_eq_one_of_isFHSCode_mds
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v) (u : Fin t' → F) :
    (S.filter fun X ↦ ∀ s : Fin t', X ⟨s.1, by omega⟩ = u s).card = 1 := by
  simpa using card_filter_prefix_eq_pow_of_isFHSCode_mds hS hm ht1 ht le_rfl u

/-- Concrete joint non-vacuity witness for `IsFHSCode` (MDS parameters `v = 3, m = 3, t' = 2`),
canonical `Matrix.IsOrthogonalArray`, `MitigationM1`, `MitigationM2`, and `MitigationM3` over
`ZMod 3`. -/
theorem exists_isFHSCode_mds_mitigation_witness :
    ∃ (S active : Finset (Fin 3 → ZMod 3)),
      IsFHSCode 3 (3 ^ 2) 3 (3 - 2 + 1) S ∧
      S.IsOrthogonalArray 2 1 ∧
      (Matrix.of fun (r : S) (c : Fin 3) ↦ r.1 c).IsOrthogonalArray 1 3 3 2 ∧
      MitigationM1 active S ∧
      MitigationM2 S ∧
      MitigationM3 S := by
  classical
  let S : Finset (Fin 3 → ZMod 3) := (LatinSquare.add (ZMod 3)).tripleSet.toFinset
  have hOA_set : (LatinSquare.add (ZMod 3)).tripleSet.IsOrthogonalArray 2 1 :=
    (LatinSquare.add (ZMod 3)).isSetOrthogonalArray_tripleSet
  have hOA : S.IsOrthogonalArray 2 1 := by
    rw [Finset.isOrthogonalArray_def]
    simpa [S] using hOA_set
  have hMat : (Matrix.of fun (r : S) (c : Fin 3) ↦ r.1 c).IsOrthogonalArray 1 3 3 2 := by
    rw [Matrix.isOrthogonalArray_iff_orthogonalArray]
    refine ⟨by simp, ZMod.card 3, by omega, by omega, by omega, ?_⟩
    exact Finset.isOrthogonalArray_iff_orthogonalArray.mp hOA
  have hCode : IsFHSCode 3 (3 ^ 2) 3 (3 - 2 + 1) S :=
    (isOrthogonalArray_one_iff_isFHSCode_mds (ZMod.card 3) (by decide) (by omega) (by omega)).mp hOA
  have hM2 : MitigationM2 S := mitigationM2_of_isOrthogonalArray hOA (by omega) (by omega)
  have hM3 : MitigationM3 S := mitigationM3_of_isOrthogonalArray hOA (by omega) (by omega)
  let x₀ : Fin 3 → ZMod 3 := ![0, 0, 0]
  have hx₀ : x₀ ∈ S := by
    rw [Set.mem_toFinset]
    change x₀ 0 + x₀ 1 = x₀ 2
    simp [x₀]
  have hM1 : MitigationM1 {x₀} S := by
    rw [mitigationM1_iff]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx₀, fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    have hScard : S.card = 3 ^ 2 := hCode.isFHS.card_eq
    simp only [Finset.card_singleton, hScard] at hcard
    omega
  exact ⟨S, {x₀}, hCode, hOA, hMat, hM1, hM2, hM3⟩

end Papers.arxiv_1508_02570
