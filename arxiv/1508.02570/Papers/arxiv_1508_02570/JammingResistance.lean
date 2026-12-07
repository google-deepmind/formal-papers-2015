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

public import Papers.arxiv_1508_02570.ChannelMitigation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Jammer Search-Space Dynamics and Identification Lower Bound

This module formalizes the adaptive `(1 / m, 1 / m)`-jammer search space `S*_t`, lucky and unlucky
step recurrences, the generalized Lemma 4.8 cardinality `μ * (m - 1) ^ B * m ^ (t' - t)` for
`OA_μ(k, v, m, t')` (`main.tex:828-836`), the index-`1` MDS specialization (Corollary 4.9,
`main.tex:848-854`) including its binary `m = 2` boundary
(`counterexample_corollary2_binary_unlucky`), the multi-user identification lower bound
(`jammer_cannot_identify_active_lt_strength`), and the `(3, 3 ^ 2, 3)` coalition-overflow
example from v1.

## Main declarations

* `Papers.arxiv_1508_02570.jammerSearchSpace`, `Papers.arxiv_1508_02570.unluckyCount`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_eq_of_isOrthogonalArray`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_eq`:
  adaptive `(1 / m, 1 / m)`-jammer search space, unlucky-slot counter `B`, and closed-form
  cardinality `μ * (m - 1) ^ B * m ^ (t' - t)` for `OA_μ(k, v, m, t')` (Lemma 4.8,
  `main.tex:828-836`), together with the MDS specialization `μ = 1`.
* `Papers.arxiv_1508_02570.card_jammerSearchSpace_succ_mul_of_lucky_oa`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_succ_mul_and_inter_of_unlucky_oa`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_succ_mul_of_lucky`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_succ_mul_and_inter_of_unlucky`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_eq_one_of_unluckyCount_eq_zero`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_and_subset_of_unluckyCount_eq_strength`,
  `Papers.arxiv_1508_02570.one_lt_card_jammerSearchSpace_strength_of_unluckyCount_pos`,
  `Papers.arxiv_1508_02570.counterexample_corollary2_binary_unlucky`:
  lucky (`1 / m`) and unlucky (`(m - 1) / m`) step recurrences (`main.tex:817-826`), terminal
  `t = t'` regimes `B = 0`, `B = t'`, and `0 < B` (Corollary 4.9, `main.tex:848-854`), and binary
  `m = 2` boundary counterexample.
* `Papers.arxiv_1508_02570.jammerSearchSpace_gt_one_of_lt_strength`,
  `Papers.arxiv_1508_02570.jammer_cannot_identify_active_lt_strength`,
  `Papers.arxiv_1508_02570.jammerSearchSpace_singleton_eq_self`:
  active-sequence identification lower bound under `w + 1 ≤ (m - 1) ^ t'` and single-user
  tightness at `t = t'` (`main.tex:848-854`).
* `Papers.arxiv_1508_02570.unluckyExampleFHS`,
  `Papers.arxiv_1508_02570.unluckyExampleActive`,
  `Papers.arxiv_1508_02570.isFHSCode_unluckyExampleFHS`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_unluckyExample_three_slots`,
  `Papers.arxiv_1508_02570.jammerSearchSpace_unluckyExample_identifies_in_one_slot`:
  explicit `(3, 3 ^ 2, 3; 2)`-MDS scheme from v1 witnessing search-space sizes `9, 6, 4` and 1-slot
  coalition identification when `w + 1 = 6 > (3 - 1) ^ 2`.

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 805–867, Section 4.1):
  * Lines 805–836 (`main.tex:805-836`, Lemma 4.8): adaptive `(1 / m, 1 / m)`-jammer search space
    `S*_t` for an `OA_μ(k, v, m, t')` with one active sequence, lucky vs. unlucky steps, and
    `|S*_t| = μ * (m - 1) ^ B * m ^ (t' - t)`.
  * Lines 841–854 (`main.tex:841-854`, Corollary 4.9): index-`1` MDS specialization `μ = 1`
    identifying a single active sequence in `t'` slots when all-lucky, and taking `> t'` slots
    when `0 < B` (for `3 ≤ m`).
  * Lines 856–867 (`main.tex:856-867`): discussion of why the single-user search-space narrowing
    rule does not apply directly for multiple active sequences, motivating the partial-descendant
    model formalized in `Papers.arxiv_1508_02570.PartialDescendants`.

## Formalization notes

* **Single-user scope of `jammerSearchSpace`**: `jammerSearchSpace` narrows to `{X | X s = c s}` on
  lucky slots (`active.card = 1`, Lemma 4.8 and Corollary 4.9, `main.tex:828-854`). As remarked at
  `main.tex:856-867`, for multiple active sequences (`2 ≤ active.card`) a lucky slot cannot rule out
  active sequences not matching `c s`. The multi-user lower bound
  `jammer_cannot_identify_active_lt_strength` does not rely on that narrowing rule: it proves
  directly that for any `(w + 1)`-subset of size `≤ (m - 1) ^ t'` and any `t < t'`, distinct
  valid `(w + 1)`-coalitions produce identical active/inactive channel observations on slots `< t`.
* **Binary boundary `m = 2` in Corollary 4.9 (`main.tex:848-854`)**: Corollary 4.9 states without
  explicitly requiring `m ≥ 3` that if a jammer is not lucky all the time (`0 < B`) then
  identification takes more than `t'` slots. When `m = 2`, `(m - 1) ^ B = 1 ^ B = 1`, so even an
  unlucky slot leaves only one candidate and identifies `{X}` in `t'` slots;
  `one_lt_card_jammerSearchSpace_strength_of_unluckyCount_pos` makes `3 ≤ m` explicit and
  `counterexample_corollary2_binary_unlucky` witnesses the `m = 2` case.
* `unluckyExampleFHS`, `unluckyExampleActive`, and the `(3, 3 ^ 2, 3)` overflow theorems originate
  in the earlier `v1` preprint revision and are retained here.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1508_02570

/-! ### Adaptive Jammer Search Space and Closed-Form Cardinality -/

/-- Search space `S*_t` of an adaptive `(1 / m, 1 / m)`-jammer after eavesdropping on channel
trajectory `c` across the first `t` time slots: lucky slots filter to codewords matching `c s`,
while unlucky slots discard codewords matching `c s`. -/
def jammerSearchSpace {v : ℕ} {F : Type*} [DecidableEq F]
    (S active : Finset (Fin v → F)) (c : Fin v → F) : ℕ → Finset (Fin v → F)
  | 0 => S
  | s + 1 =>
    if hs : s < v then
      if ∃ Y ∈ active, Y ⟨s, hs⟩ = c ⟨s, hs⟩ then
        (jammerSearchSpace S active c s).filter (fun X ↦ X ⟨s, hs⟩ = c ⟨s, hs⟩)
      else
        (jammerSearchSpace S active c s).filter (fun X ↦ X ⟨s, hs⟩ ≠ c ⟨s, hs⟩)
    else
      jammerSearchSpace S active c s

@[simp]
theorem jammerSearchSpace_zero {v : ℕ} {F : Type*} [DecidableEq F]
    (S active : Finset (Fin v → F)) (c : Fin v → F) :
    jammerSearchSpace S active c 0 = S := by rfl

/-- On a lucky slot `s < v`, `jammerSearchSpace` filters to sequences taking channel `c s` at `s`.
-/
theorem jammerSearchSpace_succ_of_lucky {v : ℕ} {F : Type*} [DecidableEq F]
    (S active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < v)
    (hlucky : ∃ Y ∈ active, Y ⟨s, hs⟩ = c ⟨s, hs⟩) :
    jammerSearchSpace S active c (s + 1) =
      (jammerSearchSpace S active c s).filter (fun X ↦ X ⟨s, hs⟩ = c ⟨s, hs⟩) := by
  simp [jammerSearchSpace, hs, hlucky]

/-- On an unlucky slot `s < v`, `jammerSearchSpace` discards sequences taking channel `c s` at `s`.
-/
theorem jammerSearchSpace_succ_of_unlucky {v : ℕ} {F : Type*} [DecidableEq F]
    (S active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < v)
    (hunlucky : ¬ ∃ Y ∈ active, Y ⟨s, hs⟩ = c ⟨s, hs⟩) :
    jammerSearchSpace S active c (s + 1) =
      (jammerSearchSpace S active c s).filter (fun X ↦ X ⟨s, hs⟩ ≠ c ⟨s, hs⟩) := by
  simp [jammerSearchSpace, hs, hunlucky]

/-- Beyond session length `v ≤ s`, `jammerSearchSpace` stabilizes. -/
theorem jammerSearchSpace_succ_of_ge {v : ℕ} {F : Type*} [DecidableEq F]
    (S active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : v ≤ s) :
    jammerSearchSpace S active c (s + 1) = jammerSearchSpace S active c s := by
  have hnot : ¬ s < v := by omega
  simp [jammerSearchSpace, hnot]

/-- At every step `t`, `jammerSearchSpace S active c t` is a subset of `S`. -/
theorem jammerSearchSpace_subset {v : ℕ} {F : Type*} [DecidableEq F]
    (S active : Finset (Fin v → F)) (c : Fin v → F) (t : ℕ) :
    jammerSearchSpace S active c t ⊆ S := by
  induction t with
  | zero => exact Finset.Subset.refl S
  | succ s ih =>
    by_cases hs : s < v
    · by_cases hlucky : ∃ Y ∈ active, Y ⟨s, hs⟩ = c ⟨s, hs⟩
      · rw [jammerSearchSpace_succ_of_lucky S active c hs hlucky]
        exact le_trans (Finset.filter_subset _ _) ih
      · rw [jammerSearchSpace_succ_of_unlucky S active c hs hlucky]
        exact le_trans (Finset.filter_subset _ _) ih
    · rw [jammerSearchSpace_succ_of_ge S active c (by omega)]
      exact ih

/-- Exact membership characterization of `jammerSearchSpace S active c t`: a codeword `X ∈ S`
remains in the jammer's search space at step `t` if and only if at every slot `s < t`, `X s = c s`
agrees with whether `c s` is active. -/
theorem mem_jammerSearchSpace_iff {v : ℕ} {F : Type*} [DecidableEq F]
    {S active : Finset (Fin v → F)} {c : Fin v → F} {t : ℕ} {X : Fin v → F} :
    X ∈ jammerSearchSpace S active c t ↔
      X ∈ S ∧ ∀ s : Fin v, s.1 < t → (X s = c s ↔ ∃ Y ∈ active, Y s = c s) := by
  induction t with
  | zero => simp
  | succ s₀ ih =>
    by_cases hs₀ : s₀ < v
    · by_cases hlucky : ∃ Y ∈ active, Y ⟨s₀, hs₀⟩ = c ⟨s₀, hs₀⟩
      · rw [jammerSearchSpace_succ_of_lucky S active c hs₀ hlucky, Finset.mem_filter, ih]
        constructor
        · rintro ⟨⟨hXS, hprev⟩, hcur⟩
          refine ⟨hXS, fun s hs ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hprev s hlt
          · have hfin : s = ⟨s₀, hs₀⟩ := Fin.ext heq
            subst hfin
            exact ⟨fun _ ↦ hlucky, fun _ ↦ hcur⟩
        · rintro ⟨hXS, hall⟩
          exact ⟨⟨hXS, fun s hs ↦ hall s (by omega)⟩,
            (hall ⟨s₀, hs₀⟩ (Nat.lt_succ_self s₀)).mpr hlucky⟩
      · rw [jammerSearchSpace_succ_of_unlucky S active c hs₀ hlucky, Finset.mem_filter, ih]
        constructor
        · rintro ⟨⟨hXS, hprev⟩, hcur⟩
          refine ⟨hXS, fun s hs ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact hprev s hlt
          · have hfin : s = ⟨s₀, hs₀⟩ := Fin.ext heq
            subst hfin
            exact ⟨fun hx ↦ (hcur hx).elim, fun hy ↦ (hlucky hy).elim⟩
        · rintro ⟨hXS, hall⟩
          refine ⟨⟨hXS, fun s hs ↦ hall s (by omega)⟩, fun hx ↦ ?_⟩
          exact hlucky ((hall ⟨s₀, hs₀⟩ (Nat.lt_succ_self s₀)).mp hx)
    · rw [jammerSearchSpace_succ_of_ge S active c (by omega), ih]
      refine and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
      have hlt : s.1 < s₀ := lt_of_lt_of_le s.2 (by omega)
      simp [hlt, Nat.lt_succ_of_lt hlt]

/-- Number of time slots `s < t` (`s < v`) at which the jammer eavesdrops on an inactive channel
`c s` (`B` in the search-space formula). -/
def unluckyCount {v : ℕ} {F : Type*} [DecidableEq F]
    (active : Finset (Fin v → F)) (c : Fin v → F) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t ∧ ¬ ∃ Y ∈ active, Y s = c s).card

theorem unluckyCount_def {v : ℕ} {F : Type*} [DecidableEq F] :
    unluckyCount (v := v) (F := F) =
      fun active c t ↦
        ((Finset.univ : Finset (Fin v)).filter fun s ↦
          s.1 < t ∧ ¬ ∃ Y ∈ active, Y s = c s).card := by rfl

theorem unluckyCount_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (active : Finset (Fin v → F)) (c : Fin v → F) (t : ℕ) :
    unluckyCount active c t =
      ((Finset.univ : Finset (Fin v)).filter fun s ↦
        s.1 < t ∧ ¬ ∃ Y ∈ active, Y s = c s).card := by rfl

@[simp]
theorem unluckyCount_zero {v : ℕ} {F : Type*} [DecidableEq F]
    (active : Finset (Fin v → F)) (c : Fin v → F) :
    unluckyCount active c 0 = 0 := by
  simp [unluckyCount]

private lemma card_univ_filter_lt_eq {v t : ℕ} (ht : t ≤ v) :
    ((Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t).card = t := by
  let emb : Fin t ↪ Fin v := Fin.castLEEmb ht
  have heq : ((Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t) =
      Finset.univ.map emb := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hs ↦ ⟨⟨s.1, hs⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `t ≤ v`, `unluckyCount active c t` is at most `t`. -/
theorem unluckyCount_le {v : ℕ} {F : Type*} [DecidableEq F]
    (active : Finset (Fin v → F)) (c : Fin v → F) {t : ℕ} (ht : t ≤ v) :
    unluckyCount active c t ≤ t := by
  calc
    unluckyCount active c t
      ≤ ((Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t).card := by
          rw [unluckyCount_apply]
          exact Finset.card_le_card fun s hs ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact hs.1
    _ = t := card_univ_filter_lt_eq ht

/-- On a lucky slot `s < v`, `unluckyCount` is unchanged. -/
theorem unluckyCount_succ_of_lucky {v : ℕ} {F : Type*} [DecidableEq F]
    (active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < v)
    (hlucky : ∃ Y ∈ active, Y ⟨s, hs⟩ = c ⟨s, hs⟩) :
    unluckyCount active c (s + 1) = unluckyCount active c s := by
  rw [unluckyCount_apply, unluckyCount_apply]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr_lt, hnot⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hlt | heq
    · exact ⟨hlt, hnot⟩
    · have hfin : r = ⟨s, hs⟩ := Fin.ext heq
      subst hfin
      exact (hnot hlucky).elim
  · rintro ⟨hlt, hnot⟩
    exact ⟨by omega, hnot⟩

/-- On an unlucky slot `s < v`, `unluckyCount` increments by `1`. -/
theorem unluckyCount_succ_of_unlucky {v : ℕ} {F : Type*} [DecidableEq F]
    (active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < v)
    (hunlucky : ¬ ∃ Y ∈ active, Y ⟨s, hs⟩ = c ⟨s, hs⟩) :
    unluckyCount active c (s + 1) = unluckyCount active c s + 1 := by
  rw [unluckyCount_apply, unluckyCount_apply]
  have hins :
      ((Finset.univ : Finset (Fin v)).filter fun r ↦
          r.1 < s + 1 ∧ ¬ ∃ Y ∈ active, Y r = c r) =
        insert ⟨s, hs⟩
          ((Finset.univ : Finset (Fin v)).filter fun r ↦
            r.1 < s ∧ ¬ ∃ Y ∈ active, Y r = c r) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hr_lt, hnot⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hlt | heq
      · exact Or.inr ⟨hlt, hnot⟩
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | ⟨hlt, hnot⟩)
      · exact ⟨Nat.lt_succ_self s, hunlucky⟩
      · exact ⟨by omega, hnot⟩
  have hnot_mem : (⟨s, hs⟩ : Fin v) ∉
      (Finset.univ : Finset (Fin v)).filter fun r ↦ r.1 < s ∧ ¬ ∃ Y ∈ active, Y r = c r := by
    simp
  rw [hins, Finset.card_insert_of_notMem hnot_mem]

private lemma card_cylinder_avoid_hit_of_isOrthogonalArray
    {v m t' μ : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hOA : S.IsOrthogonalArray t' μ)
    (hm_card : Fintype.card F = m) (ht : t' ≤ v)
    (U L : Finset (Fin v)) (hdisj : Disjoint U L) (hcard : (U ∪ L).card ≤ t')
    (c : Fin v → F) :
    (S.filter fun X ↦ (∀ s ∈ U, X s ≠ c s) ∧ (∀ s ∈ L, X s = c s)).card =
      μ * (m - 1) ^ U.card * m ^ (t' - (U ∪ L).card) := by
  let Q : Finset (Fin v) := U ∪ L
  let g : Q → Finset F := fun s ↦
    if s.1 ∈ U then Finset.univ.erase (c s.1) else {c s.1}
  let E : Finset (Q → F) := Fintype.piFinset g
  have hflt :
      (S.filter fun X ↦ (∀ s ∈ U, X s ≠ c s) ∧ (∀ s ∈ L, X s = c s)) =
        S.filter fun X ↦ (fun s : Q ↦ X s.1) ∈ E := by
    ext X
    simp only [Finset.mem_filter, Fintype.mem_piFinset, E, g, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨hU, hL⟩ ⟨s, hsQ⟩
      rcases Finset.mem_union.mp hsQ with hsU | hsL
      · simp [hsU, hU s hsU]
      · have hs_notU : s ∉ U := Finset.disjoint_right.mp hdisj hsL
        simp [hs_notU, hL s hsL]
    · intro hQ
      refine ⟨fun s hsU ↦ ?_, fun s hsL ↦ ?_⟩
      · have hs := hQ ⟨s, Finset.mem_union_left L hsU⟩
        simpa [hsU] using hs
      · have hs_notU : s ∉ U := Finset.disjoint_right.mp hdisj hsL
        have hs := hQ ⟨s, Finset.mem_union_right U hsL⟩
        simpa [hs_notU] using hs
  have hE_card : E.card = (m - 1) ^ U.card := by
    rw [Fintype.card_piFinset]
    have hg_card : ∀ s : Q, (g s).card = if s.1 ∈ U then m - 1 else 1 := by
      intro s
      by_cases hsU : s.1 ∈ U
      · simp [g, hsU, Finset.card_erase_of_mem (Finset.mem_univ _), hm_card]
      · simp [g, hsU]
    simp only [hg_card, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hbij :
        ((Finset.univ : Finset Q).filter fun s : Q ↦ s.1 ∈ U).card = U.card := by
      refine Finset.card_bij (fun s _ ↦ s.1) ?_ ?_ ?_
      · intro s hs
        exact (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ h
        exact Subtype.ext h
      · intro s hsU
        exact ⟨⟨s, Finset.mem_union_left L hsU⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsU⟩, rfl⟩
    exact hbij
  rw [hflt, hOA.card_filter_restrict_mem Q hcard (by simpa using ht) E, hE_card, hm_card]

private lemma card_cylinder_avoid_hit
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v)
    (U L : Finset (Fin v)) (hdisj : Disjoint U L) (hcard : (U ∪ L).card ≤ t')
    (c : Fin v → F) :
    (S.filter fun X ↦ (∀ s ∈ U, X s ≠ c s) ∧ (∀ s ∈ L, X s = c s)).card =
      (m - 1) ^ U.card * m ^ (t' - (U ∪ L).card) := by
  have hm_card : Fintype.card F = m := hS.isFHS.card_alphabet
  have hOA : S.IsOrthogonalArray t' 1 :=
    (isOrthogonalArray_one_iff_isFHSCode_mds hm_card hm ht1 ht).mpr hS
  simpa using card_cylinder_avoid_hit_of_isOrthogonalArray hOA hm_card ht U L hdisj hcard c

/-- Lemma 4.8 (`main.tex:828-836`): closed-form search-space cardinality for an adaptive
`(1 / m, 1 / m)`-jammer against an orthogonal array `OA_μ(k, v, m, t')` with one active sequence:
for every `t ≤ t'`, `|S*_t| = μ * (m - 1) ^ B * m ^ (t' - t)` where `B = unluckyCount active c t`.
-/
theorem card_jammerSearchSpace_eq_of_isOrthogonalArray
    {v m t' μ : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hOA : S.IsOrthogonalArray t' μ)
    (hm_card : Fintype.card F = m) (ht : t' ≤ v)
    (active : Finset (Fin v → F)) (c : Fin v → F) {t : ℕ} (ht_le : t ≤ t') :
    (jammerSearchSpace S active c t).card =
      μ * (m - 1) ^ unluckyCount active c t * m ^ (t' - t) := by
  let U : Finset (Fin v) :=
    (Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t ∧ ¬ ∃ Y ∈ active, Y s = c s
  let L : Finset (Fin v) :=
    (Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t ∧ ∃ Y ∈ active, Y s = c s
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro s hsU hsL
    exact (Finset.mem_filter.mp hsU).2.2 (Finset.mem_filter.mp hsL).2.2
  have hunion : U ∪ L = (Finset.univ : Finset (Fin v)).filter (fun s ↦ s.1 < t) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, U, L]
    by_cases h : ∃ Y ∈ active, Y s = c s <;> simp [h]
  have hUL_card : (U ∪ L).card = t := by
    rw [hunion]
    exact card_univ_filter_lt_eq (by omega)
  have hset :
      jammerSearchSpace S active c t =
        S.filter fun X ↦ (∀ s ∈ U, X s ≠ c s) ∧ (∀ s ∈ L, X s = c s) := by
    ext X
    rw [mem_jammerSearchSpace_iff, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h
      refine ⟨fun s hsU ↦ ?_, fun s hsL ↦ ?_⟩
      · rcases (Finset.mem_filter.mp hsU).2 with ⟨hslt, hnot⟩
        exact fun hXc ↦ hnot ((h s hslt).mp hXc)
      · rcases (Finset.mem_filter.mp hsL).2 with ⟨hslt, hex⟩
        exact (h s hslt).mpr hex
    · rintro ⟨hU, hL⟩ s hslt
      by_cases hex : ∃ Y ∈ active, Y s = c s
      · have hsL : s ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hslt, hex⟩
        exact ⟨fun _ ↦ hex, fun _ ↦ hL s hsL⟩
      · have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hslt, hex⟩
        exact ⟨fun hXc ↦ (hU s hsU hXc).elim, fun h' ↦ (hex h').elim⟩
  rw [hset, card_cylinder_avoid_hit_of_isOrthogonalArray hOA hm_card ht U L hdisj (by omega) c,
    hUL_card]
  rfl

/-- Index-`1` MDS specialization of Lemma 4.8 (`main.tex:828-836, 841-843`): closed-form
search-space cardinality for an adaptive `(1 / m, 1 / m)`-jammer against a
`(v, m ^ t', m; v - t' + 1)`-MDS code: for every `t ≤ t'`, `|S*_t| = (m - 1) ^ B * m ^ (t' - t)`
where `B = unluckyCount active c t`. -/
theorem card_jammerSearchSpace_eq
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v)
    (active : Finset (Fin v → F)) (c : Fin v → F) {t : ℕ} (ht_le : t ≤ t') :
    (jammerSearchSpace S active c t).card =
      (m - 1) ^ unluckyCount active c t * m ^ (t' - t) := by
  have hm_card : Fintype.card F = m := hS.isFHS.card_alphabet
  have hOA : S.IsOrthogonalArray t' 1 :=
    (isOrthogonalArray_one_iff_isFHSCode_mds hm_card hm ht1 ht).mpr hS
  simpa using card_jammerSearchSpace_eq_of_isOrthogonalArray hOA hm_card ht active c ht_le

/-- Lucky jammer step (`s < t'`) for an `OA_μ(k, v, m, t')` (`main.tex:817-820`): eavesdropping on
an active channel shrinks the search space by an exact factor of `1 / m`. -/
theorem card_jammerSearchSpace_succ_mul_of_lucky_oa
    {v m t' μ : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hOA : S.IsOrthogonalArray t' μ)
    (hm_card : Fintype.card F = m) (ht : t' ≤ v)
    (active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < t')
    (hlucky : ∃ Y ∈ active, Y ⟨s, by omega⟩ = c ⟨s, by omega⟩) :
    (jammerSearchSpace S active c (s + 1)).card * m =
      (jammerSearchSpace S active c s).card := by
  rw [card_jammerSearchSpace_eq_of_isOrthogonalArray (t := s + 1) hOA hm_card ht active c
      (by omega),
    card_jammerSearchSpace_eq_of_isOrthogonalArray (t := s) hOA hm_card ht active c (by omega),
    unluckyCount_succ_of_lucky active c (by omega) hlucky]
  have hexp : t' - s = t' - (s + 1) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Lucky jammer step (`s < t'`) for a `(v, m ^ t', m; v - t' + 1)`-MDS code (`main.tex:817-820`):
eavesdropping on an active channel shrinks the search space by an exact factor of `1 / m`. -/
theorem card_jammerSearchSpace_succ_mul_of_lucky
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht : t' ≤ v)
    (active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < t')
    (hlucky : ∃ Y ∈ active, Y ⟨s, by omega⟩ = c ⟨s, by omega⟩) :
    (jammerSearchSpace S active c (s + 1)).card * m =
      (jammerSearchSpace S active c s).card := by
  have hm_card : Fintype.card F = m := hS.isFHS.card_alphabet
  have hOA : S.IsOrthogonalArray t' 1 :=
    (isOrthogonalArray_one_iff_isFHSCode_mds hm_card hm (by omega) ht).mpr hS
  exact card_jammerSearchSpace_succ_mul_of_lucky_oa hOA hm_card ht active c hs
    hlucky

/-- On any unlucky slot `s < v`, only inactive sequences are discarded from the search space, so
`active ∩ S*_{s + 1} = active ∩ S*_s`. -/
theorem active_inter_jammerSearchSpace_succ_of_unlucky {v : ℕ} {F : Type*} [DecidableEq F]
    (S active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < v)
    (hunlucky : ¬ ∃ Y ∈ active, Y ⟨s, hs⟩ = c ⟨s, hs⟩) :
    active ∩ jammerSearchSpace S active c (s + 1) =
      active ∩ jammerSearchSpace S active c s := by
  rw [jammerSearchSpace_succ_of_unlucky S active c hs hunlucky]
  ext X
  simp only [Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun ⟨hXa, hXs, _⟩ ↦ ⟨hXa, hXs⟩,
    fun ⟨hXa, hXs⟩ ↦ ⟨hXa, hXs, fun hXc ↦ hunlucky ⟨X, hXa, hXc⟩⟩⟩

/-- Unlucky jammer step (`s < t'`) for an `OA_μ(k, v, m, t')` (`main.tex:821-826`): eavesdropping on
an inactive channel shrinks the search space by a factor of `(m - 1) / m` while preserving all
active sequences in the search space. -/
theorem card_jammerSearchSpace_succ_mul_and_inter_of_unlucky_oa
    {v m t' μ : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hOA : S.IsOrthogonalArray t' μ)
    (hm_card : Fintype.card F = m) (ht : t' ≤ v)
    (active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < t')
    (hunlucky : ¬ ∃ Y ∈ active, Y ⟨s, by omega⟩ = c ⟨s, by omega⟩) :
    (jammerSearchSpace S active c (s + 1)).card * m =
        (m - 1) * (jammerSearchSpace S active c s).card ∧
      active ∩ jammerSearchSpace S active c (s + 1) =
        active ∩ jammerSearchSpace S active c s := by
  refine ⟨?_, active_inter_jammerSearchSpace_succ_of_unlucky S active c (by omega) hunlucky⟩
  rw [card_jammerSearchSpace_eq_of_isOrthogonalArray (t := s + 1) hOA hm_card ht active c
      (by omega),
    card_jammerSearchSpace_eq_of_isOrthogonalArray (t := s) hOA hm_card ht active c (by omega),
    unluckyCount_succ_of_unlucky active c (by omega) hunlucky]
  have hexp : t' - s = t' - (s + 1) + 1 := by omega
  rw [hexp, pow_succ, pow_succ]
  ring

/-- Unlucky jammer step (`s < t'`) for a `(v, m ^ t', m; v - t' + 1)`-MDS code
(`main.tex:821-826`): eavesdropping on an inactive channel shrinks the search space by a factor of
`(m - 1) / m` while preserving all active sequences in the search space. -/
theorem card_jammerSearchSpace_succ_mul_and_inter_of_unlucky
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht : t' ≤ v)
    (active : Finset (Fin v → F)) (c : Fin v → F) {s : ℕ} (hs : s < t')
    (hunlucky : ¬ ∃ Y ∈ active, Y ⟨s, by omega⟩ = c ⟨s, by omega⟩) :
    (jammerSearchSpace S active c (s + 1)).card * m =
        (m - 1) * (jammerSearchSpace S active c s).card ∧
      active ∩ jammerSearchSpace S active c (s + 1) =
        active ∩ jammerSearchSpace S active c s := by
  have hm_card : Fintype.card F = m := hS.isFHS.card_alphabet
  have hOA : S.IsOrthogonalArray t' 1 :=
    (isOrthogonalArray_one_iff_isFHSCode_mds hm_card hm (by omega) ht).mpr hS
  exact card_jammerSearchSpace_succ_mul_and_inter_of_unlucky_oa hOA hm_card ht
    active c hs hunlucky

/-- Whenever `unluckyCount active c t = t` (`t ≤ v`) and `active ⊆ S`, every active sequence
remains in `jammerSearchSpace S active c t` because only inactive sequences were discarded. -/
theorem active_subset_jammerSearchSpace_of_unluckyCount_eq
    {v : ℕ} {F : Type*} [DecidableEq F]
    {S active : Finset (Fin v → F)} (hact_sub : active ⊆ S)
    (c : Fin v → F) {t : ℕ} (ht : t ≤ v) (hunlucky : unluckyCount active c t = t) :
    active ⊆ jammerSearchSpace S active c t := by
  have hsub :
      ((Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t ∧ ¬ ∃ Y ∈ active, Y s = c s) ⊆
        (Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t :=
    fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.1⟩
  have heq_set :
      ((Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t ∧ ¬ ∃ Y ∈ active, Y s = c s) =
        (Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [card_univ_filter_lt_eq ht, ← unluckyCount_apply, hunlucky])
  intro X hXa
  rw [mem_jammerSearchSpace_iff]
  refine ⟨hact_sub hXa, fun s hslt ↦ ?_⟩
  have hs_mem : s ∈ (Finset.univ : Finset (Fin v)).filter fun r ↦ r.1 < t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, hslt⟩
  rw [← heq_set] at hs_mem
  have hnot : ¬ ∃ Y ∈ active, Y s = c s := (Finset.mem_filter.mp hs_mem).2.2
  exact ⟨fun hXc ↦ (hnot ⟨X, hXa, hXc⟩).elim, fun hex ↦ (hnot hex).elim⟩

/-- Corollary 4.9 (`main.tex:848-854`), terminal all-lucky regime `B = 0` at `t = t'`: in an
`OA₁(m ^ t', v, m, t')` (`(v, m ^ t', m; v - t' + 1)`-MDS scheme), if the jammer is lucky on all
`t'` slots then its search space at `t'` has cardinality `1`. -/
theorem card_jammerSearchSpace_eq_one_of_unluckyCount_eq_zero
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v)
    {active : Finset (Fin v → F)} {c : Fin v → F}
    (hB : unluckyCount active c t' = 0) :
    (jammerSearchSpace S active c t').card = 1 := by
  rw [card_jammerSearchSpace_eq hS hm ht1 ht active c le_rfl, hB]
  simp

/-- Terminal search-space regime `B = t'` at `t = t'`: if the jammer is unlucky on all `t'` slots
and `active ⊆ S`, its search space at `t'` has cardinality `(m - 1) ^ t'` and contains `active`.
-/
theorem card_jammerSearchSpace_and_subset_of_unluckyCount_eq_strength
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S active : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v) (hact_sub : active ⊆ S)
    {c : Fin v → F} (hB : unluckyCount active c t' = t') :
    (jammerSearchSpace S active c t').card = (m - 1) ^ t' ∧
      active ⊆ jammerSearchSpace S active c t' := by
  refine ⟨?_, active_subset_jammerSearchSpace_of_unluckyCount_eq hact_sub c ht hB⟩
  rw [card_jammerSearchSpace_eq hS hm ht1 ht active c le_rfl, hB]
  simp

/-- Corollary 4.9 (`main.tex:848-854`), unlucky-slot regime `0 < B` at `t = t'` (`3 ≤ m`): any
nonzero number of unlucky slots leaves `(m - 1) ^ B > 1` candidate sequences in `S*_{t'}`, forcing
identification to take more than `t'` time slots. -/
theorem one_lt_card_jammerSearchSpace_strength_of_unluckyCount_pos
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 3 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v)
    {active : Finset (Fin v → F)} {c : Fin v → F}
    (hB : 0 < unluckyCount active c t') :
    (jammerSearchSpace S active c t').card = (m - 1) ^ unluckyCount active c t' ∧
      1 < (jammerSearchSpace S active c t').card := by
  have hcard : (jammerSearchSpace S active c t').card = (m - 1) ^ unluckyCount active c t' := by
    rw [card_jammerSearchSpace_eq hS (by omega) ht1 ht active c le_rfl]
    simp
  refine ⟨hcard, ?_⟩
  rw [hcard]
  calc
    1 < 2 := by omega
    _ ≤ m - 1 := by omega
    _ ≤ (m - 1) ^ unluckyCount active c t' := Nat.le_self_pow (by omega) (m - 1)

/-- Binary alphabet boundary (`m = 2`) for Corollary 4.9 (`main.tex:848-854`): in the
`(2, 2 ^ 1, 2; 2)`-MDS repetition code `S = {![0, 0], ![1, 1]}` (`OA₁(2, 2, 2, 1)`), with a single
active sequence `![0, 0]`, listening on the inactive channel `1` at slot `0` gives `B = 1 > 0`
unlucky slots yet uniquely identifies `{![0, 0]}` in `t' = 1` slot. -/
theorem counterexample_corollary2_binary_unlucky :
    let S : Finset (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}
    let active : Finset (Fin 2 → Fin 2) := {![0, 0]}
    let c : Fin 2 → Fin 2 := ![1, 0]
    S.IsOrthogonalArray 1 1 ∧
      IsFHSCode 2 (2 ^ 1) 2 (2 - 1 + 1) S ∧
      0 < unluckyCount active c 1 ∧
      jammerSearchSpace S active c 1 = active := by
  intro S active c
  have hcard : S.card = 2 := by decide
  have hd : (S : Set (Fin 2 → Fin 2)).hammingMinDist = 2 := by
    apply le_antisymm
    · simpa using Set.hammingMinDist_le_card (C := (S : Set (Fin 2 → Fin 2)))
    · have hnt : (S : Set (Fin 2 → Fin 2)).Nontrivial :=
        ⟨![0, 0], by simp [S], ![1, 1], by simp [S], by decide⟩
      rw [Set.le_hammingMinDist_iff hnt]
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
        rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact absurd rfl hxy
      · rw [Finset.mem_singleton.mp hy1]
        decide
      · rw [Finset.mem_singleton.mp hx1]
        decide
      · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hy1] at hxy
        exact absurd rfl hxy
  have hcode : IsFHSCode 2 (2 ^ 1) 2 (2 - 1 + 1) S := by
    rw [isFHSCode_iff, isFHS_iff]
    exact ⟨⟨by simp, by simpa using hcard⟩, by simpa using hd⟩
  have hoa : S.IsOrthogonalArray 1 1 :=
    (isOrthogonalArray_one_iff_isFHSCode_mds (by simp) (by decide) (by decide)
      (by decide)).mpr hcode
  exact ⟨hoa, hcode, by decide, by decide⟩

private lemma two_le_of_add_one_le_pred_pow {w m t' : ℕ} (ht1 : 1 ≤ t')
    (hw_bd : w + 1 ≤ (m - 1) ^ t') : 2 ≤ m := by
  by_contra hlt
  have hm0 : m - 1 = 0 := by omega
  have hpow0 : (m - 1) ^ t' = 0 := by rw [hm0, zero_pow (by omega)]
  omega

/-- Before `t'` time slots (`t < t'`), the jammer's search space strictly exceeds `1` for every
eavesdropping trajectory `c`; moreover, under the coalition bound `w + 1 ≤ (m - 1) ^ t'`, an
all-unlucky trajectory satisfies `w + 1 < |S*_t|` and `active ⊂ S*_t`. -/
theorem jammerSearchSpace_gt_one_of_lt_strength
    {v m t' w : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S active : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (ht : t' ≤ v)
    (hact_sub : active ⊆ S) (hact_card : active.card = w + 1) (hw_bd : w + 1 ≤ (m - 1) ^ t')
    (c : Fin v → F) {t : ℕ} (ht_lt : t < t') :
    1 < (jammerSearchSpace S active c t).card ∧
      (unluckyCount active c t = t →
        w + 1 < (jammerSearchSpace S active c t).card ∧
          active ⊂ jammerSearchSpace S active c t) := by
  have ht1 : 1 ≤ t' := by omega
  have hm : 2 ≤ m := two_le_of_add_one_le_pred_pow ht1 hw_bd
  have hcard := card_jammerSearchSpace_eq (t := t) hS hm ht1 ht active c (by omega)
  refine ⟨?_, fun hunlucky ↦ ?_⟩
  · rw [hcard]
    have hpow1 : 1 ≤ (m - 1) ^ unluckyCount active c t := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 2 ≤ m ^ (t' - t) :=
      le_trans hm (Nat.le_self_pow (by omega) m)
    calc
      1 < 1 * 2 := by omega
      _ ≤ (m - 1) ^ unluckyCount active c t * m ^ (t' - t) := Nat.mul_le_mul hpow1 hpow2
  · have hw_lt : w + 1 < (jammerSearchSpace S active c t).card := by
      rw [hcard, hunlucky]
      have hpos : 0 < (m - 1) ^ t := Nat.pow_pos (by omega)
      have hpow_lt : (m - 1) ^ (t' - t) < m ^ (t' - t) :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      calc
        w + 1 ≤ (m - 1) ^ t' := hw_bd
        _ = (m - 1) ^ (t + (t' - t)) := by congr 1; omega
        _ = (m - 1) ^ t * (m - 1) ^ (t' - t) := pow_add (m - 1) t (t' - t)
        _ < (m - 1) ^ t * m ^ (t' - t) := Nat.mul_lt_mul_of_pos_left hpow_lt hpos
    refine ⟨hw_lt, Finset.ssubset_iff_subset_ne.mpr
      ⟨active_subset_jammerSearchSpace_of_unluckyCount_eq hact_sub c (by omega) hunlucky,
        fun heq ↦ absurd (congrArg Finset.card heq) (by omega)⟩⟩

/-- Full information-theoretic active-sequence identification lower bound: in any
`(v, m ^ t', m; v - t' + 1)`-MDS scheme with `w + 1 ≤ (m - 1) ^ t'`, after `t < t'` time slots
along any eavesdropping trajectory `c`, no candidate sequence `X` can be certified active because
there always exists an alternative valid coalition `active' ⊆ S` of size `w + 1` with `X ∉ active'`
producing identical active/inactive channel observations on all slots `s < t`. -/
theorem jammer_cannot_identify_active_lt_strength
    {v m t' w : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S active : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (ht : t' ≤ v)
    (hact_sub : active ⊆ S) (hact_card : active.card = w + 1) (hw_bd : w + 1 ≤ (m - 1) ^ t')
    (c : Fin v → F) {t : ℕ} (ht_lt : t < t') (X : Fin v → F) :
    ∃ active' : Finset (Fin v → F),
      active' ⊆ S ∧ active'.card = w + 1 ∧ X ∉ active' ∧
      ∀ s : Fin v, s.1 < t →
        ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s)) := by
  by_cases hX : X ∈ active
  · have ht1 : 1 ≤ t' := by omega
    have hm : 2 ≤ m := two_le_of_add_one_le_pred_pow ht1 hw_bd
    let U : Finset (Fin v) :=
      (Finset.univ : Finset (Fin v)).filter fun s ↦ s.1 < t ∧ ¬ ∃ Y ∈ active, Y s = c s
    let LX : Finset (Fin v) :=
      (Finset.univ : Finset (Fin v)).filter fun s ↦
        s.1 < t ∧ (∃ Y ∈ active, Y s = c s) ∧ ∀ Y ∈ active.erase X, Y s ≠ c s
    have hdisj : Disjoint U LX := by
      rw [Finset.disjoint_left]
      intro s hsU hsL
      exact (Finset.mem_filter.mp hsU).2.2 (Finset.mem_filter.mp hsL).2.2.1
    have hsub_lt : U ∪ LX ⊆ (Finset.univ : Finset (Fin v)).filter (fun s ↦ s.1 < t) := by
      intro s hs
      rcases Finset.mem_union.mp hs with hsU | hsL
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hsU).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hsL).2.1⟩
    have hUL_le_t : (U ∪ LX).card ≤ t := by
      calc
        (U ∪ LX).card ≤ ((Finset.univ : Finset (Fin v)).filter (fun s ↦ s.1 < t)).card :=
          Finset.card_le_card hsub_lt
        _ = t := card_univ_filter_lt_eq (by omega)
    let C : Finset (Fin v → F) :=
      S.filter fun Z ↦ (∀ s ∈ U, Z s ≠ c s) ∧ (∀ s ∈ LX, Z s = c s)
    have hC_card : C.card = (m - 1) ^ U.card * m ^ (t' - (U ∪ LX).card) :=
      card_cylinder_avoid_hit hS hm ht1 ht U LX hdisj (by omega) c
    have hdiff_ne : (C \ active).Nonempty := by
      rcases LX.eq_empty_or_nonempty with hLX_emp | ⟨s₀, hs₀⟩
      · have hU_le : U.card ≤ t := by simpa [hLX_emp] using hUL_le_t
        have hpos : 0 < (m - 1) ^ U.card := Nat.pow_pos (by omega)
        have hpow_lt : (m - 1) ^ (t' - U.card) < m ^ (t' - U.card) :=
          Nat.pow_lt_pow_left (by omega) (by omega)
        have hact_lt_C : active.card < C.card := by
          rw [hact_card, hC_card, hLX_emp, Finset.union_empty]
          calc
            w + 1 ≤ (m - 1) ^ t' := hw_bd
            _ = (m - 1) ^ (U.card + (t' - U.card)) := by congr 1; omega
            _ = (m - 1) ^ U.card * (m - 1) ^ (t' - U.card) := pow_add (m - 1) _ _
            _ < (m - 1) ^ U.card * m ^ (t' - U.card) := Nat.mul_lt_mul_of_pos_left hpow_lt hpos
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle := Finset.card_le_card hempty
        omega
      · have hinter_sub : C ∩ active ⊆ {X} := by
          intro Z hZ
          rcases Finset.mem_inter.mp hZ with ⟨hZC, hZa⟩
          rw [Finset.mem_singleton]
          by_contra hZX
          have hZs₀ : Z s₀ = c s₀ := (Finset.mem_filter.mp hZC).2.2 s₀ hs₀
          have hZne : Z s₀ ≠ c s₀ :=
            (Finset.mem_filter.mp hs₀).2.2.2 Z (Finset.mem_erase.mpr ⟨hZX, hZa⟩)
          exact hZne hZs₀
        have hinter_le : (C ∩ active).card ≤ 1 :=
          le_trans (Finset.card_le_card hinter_sub) (by simp)
        have h2_le_C : 2 ≤ C.card := by
          rw [hC_card]
          have h1 : 1 ≤ (m - 1) ^ U.card := Nat.one_le_pow _ _ (by omega)
          have h2 : 2 ≤ m ^ (t' - (U ∪ LX).card) :=
            le_trans hm (Nat.le_self_pow (by omega) m)
          calc
            2 = 1 * 2 := by omega
            _ ≤ (m - 1) ^ U.card * m ^ (t' - (U ∪ LX).card) := Nat.mul_le_mul h1 h2
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have heq_inter : C ∩ active = C := Finset.inter_eq_left.mpr hempty
        rw [heq_inter] at hinter_le
        omega
    obtain ⟨Z, hZdiff⟩ := hdiff_ne
    rcases Finset.mem_sdiff.mp hZdiff with ⟨hZC, hZ_not_act⟩
    rcases Finset.mem_filter.mp hZC with ⟨hZS, hZU, hZLX⟩
    refine ⟨insert Z (active.erase X), ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hZS (le_trans (Finset.erase_subset X active) hact_sub)
    · have hZ_not_erase : Z ∉ active.erase X :=
        fun h ↦ hZ_not_act (Finset.erase_subset X active h)
      rw [Finset.card_insert_of_notMem hZ_not_erase, Finset.card_erase_of_mem hX, hact_card]
      omega
    · rw [Finset.mem_insert, not_or]
      exact ⟨fun hXZ ↦ hZ_not_act (hXZ ▸ hX), Finset.notMem_erase X active⟩
    · intro s hslt
      by_cases hex : ∃ Y ∈ active, Y s = c s
      · refine ⟨fun _ ↦ hex, fun _ ↦ ?_⟩
        by_cases hex_er : ∃ Y ∈ active.erase X, Y s = c s
        · rcases hex_er with ⟨Y, hY, hYs⟩
          exact ⟨Y, Finset.mem_insert_of_mem hY, hYs⟩
        · push Not at hex_er
          have hsLX : s ∈ LX :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ s, hslt, hex, hex_er⟩
          exact ⟨Z, Finset.mem_insert_self Z _, hZLX s hsLX⟩
      · refine ⟨fun ⟨Y, hY, hYs⟩ ↦ ?_, fun h ↦ (hex h).elim⟩
        rcases Finset.mem_insert.mp hY with rfl | hYer
        · have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hslt, hex⟩
          exact (hZU s hsU hYs).elim
        · exact (hex ⟨Y, Finset.erase_subset X active hYer, hYs⟩).elim
  · exact ⟨active, hact_sub, hact_card, hX, fun _ _ ↦ Iff.rfl⟩

/-- Corollary 4.9 (`main.tex:848-854`), all-lucky identification in `t'` slots: for a single active
sequence `X ∈ S` (`w = 0`, satisfying `0 + 1 ≤ (m - 1) ^ t'`), an all-lucky trajectory following `X`
uniquely identifies `{X}` after exactly `t'` time slots. -/
theorem jammerSearchSpace_singleton_eq_self
    {v m t' : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)}
    (hS : IsFHSCode v (m ^ t') m (v - t' + 1) S)
    (hm : 2 ≤ m) (ht1 : 1 ≤ t') (ht : t' ≤ v)
    {X : Fin v → F} (hXS : X ∈ S) :
    jammerSearchSpace S {X} X t' = {X} := by
  have hX_mem : X ∈ jammerSearchSpace S {X} X t' := by
    rw [mem_jammerSearchSpace_iff]
    exact ⟨hXS, fun s _ ↦ ⟨fun _ ↦ ⟨X, Finset.mem_singleton_self X, rfl⟩, fun _ ↦ rfl⟩⟩
  have hB : unluckyCount {X} X t' = 0 := by
    rw [unluckyCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _
    simp
  have hcard := card_jammerSearchSpace_eq_one_of_unluckyCount_eq_zero hS hm ht1 ht hB
  obtain ⟨Y, hY⟩ := Finset.card_eq_one.mp hcard
  rw [hY] at hX_mem ⊢
  rw [Finset.mem_singleton.mp hX_mem]

/-! ### Explicit Coalition-Overflow Counterexample on `(3, 3 ^ 2, 3)` -/

/-- The explicit 9-codeword `(3, 3 ^ 2, 3; 2)`-MDS frequency hopping scheme over `Fin 3`
illustrating coalition overflow when `w + 1 = 6 > (3 - 1) ^ 2`. -/
def unluckyExampleFHS : Finset (Fin 3 → Fin 3) :=
  {![0, 0, 1], ![0, 1, 0], ![0, 2, 2],
   ![1, 0, 0], ![1, 1, 2], ![1, 2, 1],
   ![2, 0, 2], ![2, 1, 1], ![2, 2, 0]}

/-- The 6-sequence active coalition `{X₁, ..., X₆}` using slot-`0` channels `{0, 1}` three times
each while leaving channel `2` inactive at slot `0`. -/
def unluckyExampleActive : Finset (Fin 3 → Fin 3) :=
  {![0, 0, 1], ![0, 1, 0], ![0, 2, 2],
   ![1, 0, 0], ![1, 1, 2], ![1, 2, 1]}

/-- `unluckyExampleFHS` is an orthogonal array of strength `2` and index `1`. -/
theorem isOrthogonalArray_unluckyExampleFHS :
    unluckyExampleFHS.IsOrthogonalArray 2 1 := by
  rw [Finset.isOrthogonalArray_def, Set.isOrthogonalArray_two_one_iff_isOrthogonalArray3,
    LatinSquare.isOrthogonalArray3_iff]
  have hcard : ∀ i j : Fin 3, i ≠ j → ∀ a b : Fin 3,
      (unluckyExampleFHS.filter fun X ↦ X i = a ∧ X j = b).card = 1 := by
    decide
  intro i j hij a b
  obtain ⟨X, hX⟩ := Finset.card_eq_one.mp (hcard i j hij a b)
  have hmem : X ∈ unluckyExampleFHS ∧ X i = a ∧ X j = b := by
    have hx : X ∈ unluckyExampleFHS.filter fun Y ↦ Y i = a ∧ Y j = b :=
      hX ▸ Finset.mem_singleton_self X
    simpa only [Finset.mem_filter] using hx
  refine ⟨X, hmem, fun Y hY ↦ ?_⟩
  have hy : Y ∈ unluckyExampleFHS.filter fun Z ↦ Z i = a ∧ Z j = b :=
    Finset.mem_filter.mpr hY
  rw [hX] at hy
  exact Finset.mem_singleton.mp hy

/-- `unluckyExampleFHS` is a `(3, 3 ^ 2, 3; 2)`-MDS frequency hopping code. -/
theorem isFHSCode_unluckyExampleFHS :
    IsFHSCode 3 (3 ^ 2) 3 2 unluckyExampleFHS := by
  have h := (isOrthogonalArray_one_iff_isFHSCode_mds
    (v := 3) (m := 3) (t' := 2) (F := Fin 3) (S := unluckyExampleFHS)
    (by simp) (by omega) (by omega) (by omega)).mp isOrthogonalArray_unluckyExampleFHS
  simpa using h

/-- An all-unlucky jammer on `unluckyExampleFHS` observes search-space sizes `9, 6, 4` at time
slots `t = 0, 1, 2` (for instance with `active = {![0, 0, 1]}` and `c = ![2, 2, 0]`, which is
unlucky on all three slots `0, 1, 2`). -/
theorem card_jammerSearchSpace_unluckyExample_three_slots :
    unluckyCount ({![0, 0, 1]} : Finset (Fin 3 → Fin 3)) ![2, 2, 0] 3 = 3 ∧
      (jammerSearchSpace unluckyExampleFHS {![0, 0, 1]} ![2, 2, 0] 0).card = 9 ∧
      (jammerSearchSpace unluckyExampleFHS {![0, 0, 1]} ![2, 2, 0] 1).card = 6 ∧
      (jammerSearchSpace unluckyExampleFHS {![0, 0, 1]} ![2, 2, 0] 2).card = 4 := by
  decide

/-- When `w + 1 = 6 > (3 - 1) ^ 2 = 4` sequences `unluckyExampleActive` are active and the jammer
listens on inactive channel `2` at `t = 0`, the search space at `t = 1` equals
`unluckyExampleActive`, identifying all 6 active sequences in `1 < 2` time slot. -/
theorem jammerSearchSpace_unluckyExample_identifies_in_one_slot :
    unluckyExampleActive ⊆ unluckyExampleFHS ∧
      unluckyExampleActive.card = 6 ∧
      (3 - 1) ^ 2 < unluckyExampleActive.card ∧
      (unluckyExampleActive.image fun X ↦ X 0) = {0, 1} ∧
      (¬ ∃ Y ∈ unluckyExampleActive, Y 0 = 2) ∧
      jammerSearchSpace unluckyExampleFHS unluckyExampleActive (fun _ ↦ 2) 1 =
        unluckyExampleActive := by
  decide

end Papers.arxiv_1508_02570
