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
public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.InformationTheory.Coding.SeparableCode.CoverFreeCode
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1508_02570.JammingResistance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strongly Resilient Latin Square Frequency Hopping Scheme

This module formalizes the strongly resilient Latin square (`sR-LS`) frequency hopping scheme
(Section 5, `main.tex:1006-1051`), its two coding-theoretic interpretations as maximum distance
separable (MDS) codes / orthogonal arrays (`main.tex:1045-1048`), its optimal collision-free
`w`-throughput of `1` (`main.tex:1044, 1050`), and its full-session resilience against an adaptive
jammer under pseudorandom slot-key generation (`main.tex:1050`).

## Main declarations

* `Papers.arxiv_1508_02570.shiftLatinSquare`: right-additive shift `L + x` of a Latin square `L`
  over an additive group, together with specialized `ZMod v` shift properties
  (`main.tex:1028-1030`).
* `Papers.arxiv_1508_02570.srlsSeq`, `Papers.arxiv_1508_02570.srlsPrfSeq`,
  `Papers.arxiv_1508_02570.srlsFHS`: `sR-LS` frequency hopping sequence construction driven by a
  slot-key stream `x : Fin v → ZMod v` or pseudorandom function `F(K, s, t)` (`main.tex:1032-1044`).
* `Papers.arxiv_1508_02570.isFHSCode_srlsFHS`,
  `Papers.arxiv_1508_02570.isOrthogonalArray_srlsFHS`,
  `Papers.arxiv_1508_02570.worstSchemeThroughput_srlsFHS_eq_one`,
  `Papers.arxiv_1508_02570.worstSchemeThroughput_sub_one_srlsFHS_eq_one`,
  `Papers.arxiv_1508_02570.isCoverFreeCode_srlsFHS`: first MDS viewpoint `(v, v, v; v)`
  (`main.tex:1046`) and optimal collision-free `w`-throughput `1` for all `w < v`
  (`main.tex:1044, 1050`).
* `Papers.arxiv_1508_02570.ambientZModFHS`,
  `Papers.arxiv_1508_02570.isFHSCode_ambientZModFHS`,
  `Papers.arxiv_1508_02570.isOrthogonalArray_ambientZModFHS`,
  `Papers.arxiv_1508_02570.srlsSeqKeyEquiv`,
  `Papers.arxiv_1508_02570.card_slotKeys_making_channel_active`,
  `Papers.arxiv_1508_02570.ambientZModFHS_full_session_resilience`,
  `Papers.arxiv_1508_02570.card_jammerSearchSpace_ambientZModFHS_srlsFHS`,
  `Papers.arxiv_1508_02570.counterexample_ambientZModFHS_unlucky_gt_pred_pow`: second MDS
  viewpoint `(v, v ^ v, v; 1)` (`main.tex:1047`), uniform slot-key channel distribution independent
  of past slot keys, full-session non-identification (`γ v = v`, `main.tex:1050`), and exact
  boundary between `w + 1 ≤ (v - 1) ^ v` and `w < v ^ v`.

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 1006–1051): Section 5,
  including additive shifts of Latin squares (`main.tex:1028-1030`), the `sR-LS` pseudorandom
  frequency hopping construction (`main.tex:1032-1044`), the `(v, v, v; v)` and `(v, v^v, v; 1)`
  MDS code viewpoints (`main.tex:1045-1048`), maximum `w`-throughput `1`, and full-session adaptive
  jammer resistance `γ v = v` (`main.tex:1050`).

## Formalization notes

* In the `(v, v ^ v, v; 1)`-MDS viewpoint (`ambientZModFHS v`, `main.tex:1047`), general
  unconditional coalition indistinguishability for `t < v` requires `w + 1 ≤ (v - 1) ^ v` rather
  than `w < v ^ v` (a condition present in the earlier `v1` preprint revision and shown sharp by
  `counterexample_ambientZModFHS_unlucky_gt_pred_pow`). That bound holds automatically for every
  `sR-LS` interference budget `w < v` whenever `3 ≤ v` (`add_one_le_pred_pow_self`), while when
  all `v` session sequences `srlsFHS L x` are active every slot is lucky (`unluckyCount = 0`) for
  all `2 ≤ v` (`card_jammerSearchSpace_ambientZModFHS_srlsFHS`). Note also that under the paper's
  notation (`main.tex:461, 617`), `(v, k, m; ρ̂_w)-FHS` places worst-case throughput in the fourth
  slot while `(v, k, m; d)-code` places minimum distance there: `main.tex:1046` validly writes
  `(v, v, v; 1)-FHS` for worst-case throughput `1` and minimum distance `v` (`isFHSCode_srlsFHS`
  records the `(v, v, v; v)`-code parameters), whereas `main.tex:1047` writes `(v, v^v, v; 1)-FHS`
  for the ambient MDS code of minimum distance `1` (conflating `-FHS` with `-code`, since for
  `v ≥ 2` its worst-case `w`-throughput is `1 / v < 1` for `w = 1` and `0` for `2 ≤ w < v ^ v`).
  Documented under `## Formalization Notes` in `Papers/arxiv_1508_02570/README.md`.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Finset
export PaperLib.Finset (IsCoverFreeCode)
end Finset

namespace Papers.arxiv_1508_02570

open PaperLib

/-! ### Additive Shifts of Latin Squares -/

/-- Right-additive shift `L + x` of a Latin square `L` over an additive group `A`, mapping each
cell `(i, j)` to `L i j + x`. -/
def shiftLatinSquare {A : Type*} [AddGroup A] (L : LatinSquare A) (x : A) : LatinSquare A where
  toFun i j := L i j + x
  row_bijective i := (Equiv.addRight x).bijective.comp (L.row_bijective i)
  col_bijective j := (Equiv.addRight x).bijective.comp (L.col_bijective j)

/-- Structural characterization of `shiftLatinSquare`. -/
theorem shiftLatinSquare_def {A : Type*} [AddGroup A] (L : LatinSquare A) (x : A) :
    shiftLatinSquare L x =
      ⟨fun i j ↦ L i j + x,
        fun i ↦ (Equiv.addRight x).bijective.comp (L.row_bijective i),
        fun j ↦ (Equiv.addRight x).bijective.comp (L.col_bijective j)⟩ := by
  rfl

/-- Evaluating `shiftLatinSquare L x` at `(i, j)` adds `x` on the right to `L i j`. -/
@[simp]
theorem shiftLatinSquare_apply {A : Type*} [AddGroup A] (L : LatinSquare A) (x i j : A) :
    shiftLatinSquare L x i j = L i j + x := by
  rfl

/-- Shifting a Latin square by `0` leaves it unchanged. -/
@[simp]
theorem shiftLatinSquare_zero {A : Type*} [AddGroup A] (L : LatinSquare A) :
    shiftLatinSquare L 0 = L := by
  ext i j
  simp

/-- Consecutive right-additive shifts compose via group addition. -/
theorem shiftLatinSquare_add {A : Type*} [AddGroup A] (L : LatinSquare A) (x y : A) :
    shiftLatinSquare (shiftLatinSquare L x) y = shiftLatinSquare L (x + y) := by
  ext i j
  simp [add_assoc]

/-- Every row of `shiftLatinSquare L x` is a bijection on `A`. -/
theorem shiftLatinSquare_row_bijective {A : Type*} [AddGroup A] (L : LatinSquare A) (x i : A) :
    Function.Bijective (fun j ↦ shiftLatinSquare L x i j) :=
  (shiftLatinSquare L x).row_bijective i

/-- Every column of `shiftLatinSquare L x` is a bijection on `A`. -/
theorem shiftLatinSquare_col_bijective {A : Type*} [AddGroup A] (L : LatinSquare A) (x j : A) :
    Function.Bijective (fun i ↦ shiftLatinSquare L x i j) :=
  (shiftLatinSquare L x).col_bijective j

/-- The underlying binary array of `shiftLatinSquare L x` satisfies `IsLatinSquare`. -/
theorem isLatinSquare_shiftLatinSquare {A : Type*} [AddGroup A] (L : LatinSquare A) (x : A) :
    IsLatinSquare (shiftLatinSquare L x) :=
  (shiftLatinSquare L x).isLatinSquare

/-- Over `ZMod v`, adding a constant offset `x` to every entry of a Latin square `L` yields a
Latin square. -/
theorem isLatinSquare_zmod_add {v : ℕ} (L : LatinSquare (ZMod v)) (x : ZMod v) :
    IsLatinSquare (fun i j : ZMod v ↦ L i j + x) :=
  (shiftLatinSquare L x).isLatinSquare

/-- Over `ZMod v` (`v ≠ 0`), the canonical representative of `shiftLatinSquare L x i j` in
`{0, ..., v - 1}` is `((L i j).val + x.val) % v`. -/
theorem val_shiftLatinSquare_zmod {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x i j : ZMod v) :
    (shiftLatinSquare L x i j).val = ((L i j).val + x.val) % v := by
  rw [shiftLatinSquare_apply, ZMod.val_add]

/-! ### Strongly Resilient Latin Square (`sR-LS`) Scheme Construction -/

/-- The `i`-th frequency hopping sequence in the strongly resilient Latin square (`sR-LS`) scheme
associated with a Latin square `L` over `ZMod v` and slot-key stream `x : Fin v → ZMod v`. -/
def srlsSeq {v : ℕ} (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v) (i : ZMod v) :
    Fin v → ZMod v :=
  fun t ↦ L i (t.1 : ZMod v) + x t

/-- Unapplied characterization of `srlsSeq`. -/
theorem srlsSeq_def {v : ℕ} (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v) :
    srlsSeq L x = fun i t ↦ L i (t.1 : ZMod v) + x t := by
  rfl

/-- At time slot `t`, the `i`-th `sR-LS` sequence hops to `L i (t.1 : ZMod v) + x t`. -/
@[simp]
theorem srlsSeq_apply {v : ℕ} (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v)
    (i : ZMod v) (t : Fin v) :
    srlsSeq L x i t = L i (t.1 : ZMod v) + x t := by
  rfl

/-- At each time slot `t`, `srlsSeq L x i t` reads entry `(i, t)` from the slot-shifted Latin
square `shiftLatinSquare L (x t)`. -/
theorem srlsSeq_eq_shiftLatinSquare {v : ℕ} (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v)
    (i : ZMod v) (t : Fin v) :
    srlsSeq L x i t = shiftLatinSquare L (x t) i (t.1 : ZMod v) := by
  rfl

/-- For a constant slot-key stream `fun _ ↦ c`, `srlsSeq` coincides with reading rows of the
single shifted Latin square `shiftLatinSquare L c`. -/
theorem srlsSeq_const_eq_shiftLatinSquare {v : ℕ} (L : LatinSquare (ZMod v))
    (c i : ZMod v) (t : Fin v) :
    srlsSeq L (fun _ ↦ c) i t = shiftLatinSquare L c i (t.1 : ZMod v) := by
  rfl

/-- The `i`-th `sR-LS` sequence generated from a shared long-term key `K`, session number `s`,
and pseudorandom slot-key generator `F : Key → Session → Fin v → ZMod v`. -/
def srlsPrfSeq {v : ℕ} {Key Session : Type*} (L : LatinSquare (ZMod v))
    (F : Key → Session → Fin v → ZMod v) (K : Key) (s : Session) (i : ZMod v) :
    Fin v → ZMod v :=
  srlsSeq L (F K s) i

/-- Unapplied characterization of `srlsPrfSeq` in terms of `srlsSeq`. -/
theorem srlsPrfSeq_def {v : ℕ} {Key Session : Type*} (L : LatinSquare (ZMod v))
    (F : Key → Session → Fin v → ZMod v) (K : Key) (s : Session) :
    srlsPrfSeq L F K s = srlsSeq L (F K s) := by
  rfl

/-- Evaluating `srlsPrfSeq` at user `i` and slot `t` adds the slot key `F K s t` to `L i t`. -/
@[simp]
theorem srlsPrfSeq_apply {v : ℕ} {Key Session : Type*} (L : LatinSquare (ZMod v))
    (F : Key → Session → Fin v → ZMod v) (K : Key) (s : Session) (i : ZMod v) (t : Fin v) :
    srlsPrfSeq L F K s i t = L i (t.1 : ZMod v) + F K s t := by
  rfl

/-- The finite set of `v` session frequency hopping sequences of the `sR-LS` scheme determined by
Latin square `L` and slot-key stream `x`. -/
def srlsFHS {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v) :
    Finset (Fin v → ZMod v) :=
  Finset.univ.image (srlsSeq L x)

/-- Structural characterization of `srlsFHS` as the image of `ZMod v` under `srlsSeq L x`. -/
theorem srlsFHS_def {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v) :
    srlsFHS L x = Finset.univ.image (srlsSeq L x) := by
  rfl

/-- Membership characterization for `srlsFHS L x`. -/
@[simp]
theorem mem_srlsFHS {v : ℕ} [NeZero v] {L : LatinSquare (ZMod v)} {x : Fin v → ZMod v}
    {X : Fin v → ZMod v} :
    X ∈ srlsFHS L x ↔ ∃ i : ZMod v, srlsSeq L x i = X := by
  simp [srlsFHS_def]

/-- Every user's sequence `srlsSeq L x i` belongs to `srlsFHS L x`. -/
theorem srlsSeq_mem_srlsFHS {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) (i : ZMod v) :
    srlsSeq L x i ∈ srlsFHS L x :=
  mem_srlsFHS.mpr ⟨i, rfl⟩

/-! ### Collision-Freedom, First MDS Viewpoint, and Maximum Throughput `1` -/

/-- At every time slot `t : Fin v`, the map assigning each user `i : ZMod v` to its active channel
`srlsSeq L x i t` is a bijection on `ZMod v`, so all `v` channels at slot `t` are distinct. -/
theorem srlsSeq_eval_bijective {v : ℕ} (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v)
    (t : Fin v) :
    Function.Bijective (fun i : ZMod v ↦ srlsSeq L x i t) :=
  (shiftLatinSquare L (x t)).col_bijective (t.1 : ZMod v)

/-- Distinct users never occupy the same frequency channel at any time slot `t`. -/
theorem srlsSeq_ne_at_slot {v : ℕ} (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v)
    {i₁ i₂ : ZMod v} (hi : i₁ ≠ i₂) (t : Fin v) :
    srlsSeq L x i₁ t ≠ srlsSeq L x i₂ t :=
  fun h ↦ hi ((srlsSeq_eval_bijective L x t).injective h)

/-- Any two distinct user sequences in the `sR-LS` scheme disagree at every time slot and
therefore have pairwise Hamming distance equal to the full session length `v`. -/
theorem hammingDist_srlsSeq_eq {v : ℕ} (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v)
    {i₁ i₂ : ZMod v} (hi : i₁ ≠ i₂) :
    hammingDist (srlsSeq L x i₁) (srlsSeq L x i₂) = v := by
  have hd : hammingDist (srlsSeq L x i₁) (srlsSeq L x i₂) =
      (Finset.univ.filter fun t : Fin v ↦ srlsSeq L x i₁ t ≠ srlsSeq L x i₂ t).card := rfl
  rw [hd, Finset.filter_eq_self.mpr fun t _ ↦ srlsSeq_ne_at_slot L x hi t]
  simp

/-- Whenever `1 ≤ v`, the user-to-sequence assignment `srlsSeq L x` is injective. -/
theorem srlsSeq_injective {v : ℕ} (hv : 1 ≤ v) (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) :
    Function.Injective (srlsSeq L x) := by
  intro i₁ i₂ h
  exact (srlsSeq_eval_bijective L x ⟨0, hv⟩).injective (congr_fun h ⟨0, hv⟩)

/-- Whenever `1 ≤ v`, distinct constant shifts `c : ZMod v` yield distinct indexed `sR-LS`
sequence families `srlsSeq L (fun _ ↦ c)`. -/
theorem srlsSeq_const_injective {v : ℕ} (hv : 1 ≤ v) (L : LatinSquare (ZMod v)) :
    Function.Injective (fun c : ZMod v ↦ srlsSeq L (fun _ ↦ c)) := by
  intro c₁ c₂ h
  have h0 := congr_fun (congr_fun h 0) ⟨0, hv⟩
  simp only [srlsSeq_apply] at h0
  exact add_left_cancel h0

/-- The session scheme `srlsFHS L x` contains exactly `v` frequency hopping sequences. -/
@[simp]
theorem card_srlsFHS {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v) :
    (srlsFHS L x).card = v := by
  have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (NeZero.ne v)
  rw [srlsFHS_def, Finset.card_image_of_injective _ (srlsSeq_injective hv L x),
    Finset.card_univ, ZMod.card]

/-- For every `v ≠ 0`, `srlsFHS L x` is a `(v, v, v)`-frequency hopping scheme. -/
theorem isFHS_srlsFHS {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v) :
    IsFHS v v v (srlsFHS L x) := by
  rw [isFHS_iff]
  exact ⟨ZMod.card v, card_srlsFHS L x⟩

/-- For `2 ≤ v`, the minimum pairwise Hamming distance of `srlsFHS L x` equals `v`. -/
theorem hammingMinDist_srlsFHS {v : ℕ} [NeZero v] (hv : 2 ≤ v) (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) :
    (srlsFHS L x : Set (Fin v → ZMod v)).hammingMinDist = v := by
  have hnt : (srlsFHS L x : Set (Fin v → ZMod v)).Nontrivial := by
    have hcardZ : 1 < Fintype.card (ZMod v) := by
      rw [ZMod.card]
      omega
    obtain ⟨i₁, i₂, hi⟩ := Fintype.exists_pair_of_one_lt_card hcardZ
    exact ⟨srlsSeq L x i₁, srlsSeq_mem_srlsFHS L x i₁,
      srlsSeq L x i₂, srlsSeq_mem_srlsFHS L x i₂,
      fun h ↦ hi (srlsSeq_injective (by omega) L x h)⟩
  apply le_antisymm
  · simpa using (Set.hammingMinDist_le_card (C := (srlsFHS L x : Set (Fin v → ZMod v))))
  · rw [Set.le_hammingMinDist_iff hnt]
    intro X hX Y hY hXY
    obtain ⟨i₁, rfl⟩ := mem_srlsFHS.mp hX
    obtain ⟨i₂, rfl⟩ := mem_srlsFHS.mp hY
    have hi : i₁ ≠ i₂ := fun h ↦ hXY (congrArg (srlsSeq L x) h)
    rw [hammingDist_srlsSeq_eq L x hi]

/-- **First MDS Viewpoint**: for `2 ≤ v`, `srlsFHS L x` is a `(v, v, v; v)`-code, attaining the
Singleton bound `k = v ^ (v - v + 1)` with minimum Hamming distance `v`. -/
theorem isFHSCode_srlsFHS {v : ℕ} [NeZero v] (hv : 2 ≤ v) (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) :
    IsFHSCode v v v v (srlsFHS L x) := by
  rw [isFHSCode_iff]
  exact ⟨isFHS_srlsFHS L x, hammingMinDist_srlsFHS hv L x⟩

/-- Every session scheme `srlsFHS L x` forms an orthogonal array of strength `1` and index `1`. -/
theorem isOrthogonalArray_srlsFHS {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) :
    (srlsFHS L x).IsOrthogonalArray 1 1 := by
  rw [Finset.isOrthogonalArray_iff_card_filter]
  intro T hT u
  obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp hT
  let e := Equiv.ofBijective (fun i : ZMod v ↦ srlsSeq L x i t₀) (srlsSeq_eval_bijective L x t₀)
  let i₀ : ZMod v := e.symm (u ⟨t₀, Finset.mem_singleton_self t₀⟩)
  have hfilt :
      ((srlsFHS L x).filter fun X ↦ ∀ s : ({t₀} : Finset (Fin v)), X s = u s) =
        {srlsSeq L x i₀} := by
    ext X
    simp only [Finset.mem_filter, mem_srlsFHS, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hX⟩
      have hi : e i = u ⟨t₀, Finset.mem_singleton_self t₀⟩ :=
        hX ⟨t₀, Finset.mem_singleton_self t₀⟩
      have hii₀ : i = i₀ := by
        change i = e.symm (u ⟨t₀, Finset.mem_singleton_self t₀⟩)
        rw [← hi, e.symm_apply_apply]
      rw [hii₀]
    · rintro rfl
      refine ⟨⟨i₀, rfl⟩, fun s ↦ ?_⟩
      have hs : s = ⟨t₀, Finset.mem_singleton_self t₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp s.2)
      rw [hs]
      exact e.apply_symm_apply (u ⟨t₀, Finset.mem_singleton_self t₀⟩)
  rw [hfilt, Finset.card_singleton]

/-- Any sequence `X ∈ srlsFHS L x` has zero Hamming group correlation against any subset `U` of
other sequences in `srlsFHS L x`. -/
theorem hammingGroupCorr_srlsFHS_eq_zero {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) {X : Fin v → ZMod v} (hX : X ∈ srlsFHS L x)
    {U : Finset (Fin v → ZMod v)} (hU : U ⊆ (srlsFHS L x).erase X) :
    hammingGroupCorr X U = 0 := by
  rw [hammingGroupCorr_eq_zero_iff]
  intro t Y hYU
  have hYerase := hU hYU
  have hYX : Y ≠ X := (Finset.mem_erase.mp hYerase).1
  have hY : Y ∈ srlsFHS L x := (Finset.mem_erase.mp hYerase).2
  obtain ⟨i₁, rfl⟩ := mem_srlsFHS.mp hX
  obtain ⟨i₂, rfl⟩ := mem_srlsFHS.mp hY
  have hi : i₁ ≠ i₂ := fun h ↦ hYX (congrArg (srlsSeq L x) h.symm)
  exact srlsSeq_ne_at_slot L x hi t

/-- Any sequence `X ∈ srlsFHS L x` achieves collision-free individual throughput `1` against any
interfering subset `U ⊆ (srlsFHS L x).erase X`. -/
theorem seqThroughput_srlsFHS_eq_one {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) {X : Fin v → ZMod v} (hX : X ∈ srlsFHS L x)
    {U : Finset (Fin v → ZMod v)} (hU : U ⊆ (srlsFHS L x).erase X) :
    seqThroughput X U = 1 := by
  have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (NeZero.ne v)
  exact (seqThroughput_eq_one_iff hv X U).mpr (hammingGroupCorr_srlsFHS_eq_zero L x hX hU)

/-- For every `w < v`, the worst-case `w`-throughput of `srlsFHS L x` equals the maximum
achievable value `1`. -/
theorem worstSchemeThroughput_srlsFHS_eq_one {v w : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) (hw : w < v) :
    worstSchemeThroughput w (srlsFHS L x) = 1 := by
  have hw' : w < (srlsFHS L x).card := by rwa [card_srlsFHS]
  apply le_antisymm (worstSchemeThroughput_le_one hw')
  rw [le_worstSchemeThroughput_iff hw']
  intro U hU X hX
  rcases Finset.mem_powersetCard.mp hU with ⟨hUS, _⟩
  rcases Finset.mem_sdiff.mp hX with ⟨hXS, hXU⟩
  have hUerase : U ⊆ (srlsFHS L x).erase X := Finset.subset_erase.mpr ⟨hUS, hXU⟩
  rw [seqThroughput_srlsFHS_eq_one L x hXS hUerase]

/-- For every `w < v`, the average `w`-throughput of `srlsFHS L x` equals `1`. -/
theorem avgSchemeThroughput_srlsFHS_eq_one {v w : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) (hw : w < v) :
    avgSchemeThroughput w (srlsFHS L x) = 1 := by
  rw [avgSchemeThroughput_apply, card_srlsFHS]
  have hsub : ∀ V ∈ (srlsFHS L x).powersetCard (w + 1), avgSubsetThroughput w V = 1 := by
    intro V hV
    rcases Finset.mem_powersetCard.mp hV with ⟨hVS, hVcard⟩
    rw [avgSubsetThroughput_apply]
    have hseq : ∀ X ∈ V, seqThroughput X (V.erase X) = 1 := fun X hXV ↦
      seqThroughput_srlsFHS_eq_one L x (hVS hXV) (Finset.erase_subset_erase X hVS)
    rw [Finset.sum_congr rfl hseq, Finset.sum_const, hVcard, nsmul_eq_mul, mul_one]
    have hw1 : (w + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    exact one_div_mul_cancel hw1
  rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_powersetCard, card_srlsFHS,
    nsmul_eq_mul, mul_one]
  have hc : (v.choose (w + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  exact one_div_mul_cancel hc

/-- In the presence of up to `v - 1` simultaneous interfering users, `srlsFHS L x` achieves a
worst-case `(v - 1)`-throughput of `1`. -/
theorem worstSchemeThroughput_sub_one_srlsFHS_eq_one {v : ℕ} [NeZero v]
    (L : LatinSquare (ZMod v)) (x : Fin v → ZMod v) :
    worstSchemeThroughput (v - 1) (srlsFHS L x) = 1 :=
  worstSchemeThroughput_srlsFHS_eq_one L x (Nat.sub_lt (NeZero.pos v) Nat.zero_lt_one)

/-- Every session scheme `srlsFHS L x` is a `(w, α)`-cover-free code for all `w` and all
thresholds `α < 1`. -/
theorem isCoverFreeCode_srlsFHS {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) (w : ℕ) {α : ℝ} (hα : α < 1) :
    (srlsFHS L x).IsCoverFreeCode w α := by
  rw [Finset.isCoverFreeCode_iff]
  intro P hP _ z hz hzP
  have hPerase : P ⊆ (srlsFHS L x).erase z := Finset.subset_erase.mpr ⟨hP, hzP⟩
  have hzero : (Finset.coordAgreement z P).card = 0 := by
    rw [Finset.coordAgreement_def, ← hammingGroupCorr_apply]
    exact hammingGroupCorr_srlsFHS_eq_zero L x hz hPerase
  rw [hzero, Nat.cast_zero, Fintype.card_fin]
  have hv : (0 : ℝ) < v := by exact_mod_cast NeZero.pos v
  exact mul_pos (by linarith) hv

/-- When `w < v`, `srlsFHS L x` is a `(w, α)`-cover-free code if and only if `α < 1`. -/
theorem isCoverFreeCode_srlsFHS_iff {v w : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) (hw : w < v) {α : ℝ} :
    (srlsFHS L x).IsCoverFreeCode w α ↔ α < 1 := by
  refine ⟨fun h ↦ ?_, isCoverFreeCode_srlsFHS L x w⟩
  rw [Finset.isCoverFreeCode_iff] at h
  have hne : ((srlsFHS L x).powersetCard (w + 1)).Nonempty := by
    rw [Finset.powersetCard_nonempty, card_srlsFHS]
    omega
  obtain ⟨V, hV⟩ := hne
  rcases Finset.mem_powersetCard.mp hV with ⟨hVS, hVcard⟩
  obtain ⟨z, hzV⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hPV : (V.erase z).card = w := by
    rw [Finset.card_erase_of_mem hzV, hVcard]
    omega
  have hlt := h (V.erase z) (le_trans (Finset.erase_subset z V) hVS) hPV
    z (hVS hzV) (Finset.notMem_erase z V)
  have hpos : 0 < (1 - α) * (v : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (Finset.coordAgreement z (V.erase z)).card := by positivity
    simpa [Fintype.card_fin] using lt_of_le_of_lt hnonneg hlt
  have hv : (0 : ℝ) < v := by exact_mod_cast NeZero.pos v
  nlinarith

/-! ### Second MDS Viewpoint and Full-Session Adaptive Jammer Resilience -/

/-- The ambient `(v, v ^ v, v; 1)` frequency hopping scheme consisting of all `v ^ v` sequences
of length `v` over `ZMod v`, from which the slot-key generator selects `v` session sequences. -/
def ambientZModFHS (v : ℕ) [NeZero v] : Finset (Fin v → ZMod v) :=
  Finset.univ

/-- Structural characterization of `ambientZModFHS`. -/
theorem ambientZModFHS_def (v : ℕ) [NeZero v] :
    ambientZModFHS v = Finset.univ := by
  rfl

/-- Every sequence `X : Fin v → ZMod v` belongs to `ambientZModFHS v`. -/
@[simp]
theorem mem_ambientZModFHS {v : ℕ} [NeZero v] (X : Fin v → ZMod v) :
    X ∈ ambientZModFHS v := by
  simp [ambientZModFHS_def]

/-- The ambient scheme `ambientZModFHS v` has cardinality `v ^ v`. -/
@[simp]
theorem card_ambientZModFHS (v : ℕ) [NeZero v] :
    (ambientZModFHS v).card = v ^ v := by
  simp [ambientZModFHS_def]

/-- For every Latin square `L` and slot-key stream `x`, the session scheme `srlsFHS L x` is a
`v`-element subset of `ambientZModFHS v`. -/
theorem srlsFHS_subset_ambientZModFHS {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x : Fin v → ZMod v) :
    srlsFHS L x ⊆ ambientZModFHS v := by
  intro X _
  exact mem_ambientZModFHS X

/-- For every `v ≠ 0`, `ambientZModFHS v` is a `(v, v ^ v, v)`-frequency hopping scheme. -/
theorem isFHS_ambientZModFHS (v : ℕ) [NeZero v] :
    IsFHS v (v ^ v) v (ambientZModFHS v) := by
  rw [isFHS_iff]
  exact ⟨ZMod.card v, card_ambientZModFHS v⟩

/-- The ambient scheme `ambientZModFHS v` is an orthogonal array of full strength `v` and
index `1`. -/
theorem isOrthogonalArray_ambientZModFHS (v : ℕ) [NeZero v] :
    (ambientZModFHS v).IsOrthogonalArray v 1 := by
  have h := Finset.isOrthogonalArray_univ (ι := Fin v) (α := ZMod v) (t := v) (by simp)
  simpa [ambientZModFHS_def] using h

/-- **Second MDS Viewpoint**: for `2 ≤ v`, `ambientZModFHS v` is a `(v, v ^ v, v; 1)`-code, i.e.
an MDS code of minimum Hamming distance `1`. -/
theorem isFHSCode_ambientZModFHS {v : ℕ} [NeZero v] (hv : 2 ≤ v) :
    IsFHSCode v (v ^ v) v 1 (ambientZModFHS v) := by
  rw [isFHSCode_iff]
  refine ⟨isFHS_ambientZModFHS v, ?_⟩
  have hα : 2 ≤ Fintype.card (ZMod v) := by simpa [ZMod.card] using hv
  have ht1 : 1 ≤ v := by omega
  have ht : v ≤ Fintype.card (Fin v) := by simp
  have hoa := (Finset.isOrthogonalArray_one_iff_card_and_hammingMinDist hα ht1 ht).mp
    (isOrthogonalArray_ambientZModFHS v)
  simpa using hoa.2

/-- Bijection between slot-key streams `x : Fin v → ZMod v` and the resulting hopping sequence
`srlsSeq L x i` of user `i`, showing that uniform random slot keys induce the uniform distribution
over `ambientZModFHS v` for each legitimate user. -/
def srlsSeqKeyEquiv {v : ℕ} (L : LatinSquare (ZMod v)) (i : ZMod v) :
    (Fin v → ZMod v) ≃ (Fin v → ZMod v) where
  toFun x := srlsSeq L x i
  invFun X t := X t - L i (t.1 : ZMod v)
  left_inv x := by
    ext t
    simp
  right_inv X := by
    ext t
    simp

/-- Applying `srlsSeqKeyEquiv L i` to a slot-key stream `x` produces `srlsSeq L x i`. -/
@[simp]
theorem srlsSeqKeyEquiv_apply {v : ℕ} (L : LatinSquare (ZMod v)) (i : ZMod v)
    (x : Fin v → ZMod v) :
    srlsSeqKeyEquiv L i x = srlsSeq L x i := by
  rfl

/-- Applying `(srlsSeqKeyEquiv L i).symm` to `X` recovers the slot key `X t - L i t` at `t`. -/
@[simp]
theorem srlsSeqKeyEquiv_symm_apply {v : ℕ} (L : LatinSquare (ZMod v)) (i : ZMod v)
    (X : Fin v → ZMod v) (t : Fin v) :
    (srlsSeqKeyEquiv L i).symm X t = X t - L i (t.1 : ZMod v) := by
  rfl

/-- For every user `i : ZMod v`, the map `x ↦ srlsSeq L x i` is bijective on `Fin v → ZMod v`. -/
theorem srlsSeq_key_bijective {v : ℕ} (L : LatinSquare (ZMod v)) (i : ZMod v) :
    Function.Bijective (fun x : Fin v → ZMod v ↦ srlsSeq L x i) :=
  (srlsSeqKeyEquiv L i).bijective

/-- **Per-slot active-channel uniformity**: for any active user set `A : Finset (ZMod v)`, any
time slot `t : Fin v`, and any channel `c : ZMod v`, the number of single-slot keys `k_t : ZMod v`
making channel `c` active at slot `t` equals `A.card`, independent of `c`, `t`, and all past
slot keys. -/
theorem card_slotKeys_making_channel_active {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (A : Finset (ZMod v)) (t : Fin v) (c : ZMod v) :
    (Finset.univ.filter fun k_t : ZMod v ↦
        ∃ i ∈ A, L i (t.1 : ZMod v) + k_t = c).card = A.card := by
  have hinj : Function.Injective (fun i : ZMod v ↦ c - L i (t.1 : ZMod v)) := by
    intro i₁ i₂ h
    have hsub : L i₁ (t.1 : ZMod v) = L i₂ (t.1 : ZMod v) := by
      have := congrArg (fun z ↦ c - z) h
      simpa using this
    exact L.col_injective (t.1 : ZMod v) hsub
  have heq :
      (Finset.univ.filter fun k_t : ZMod v ↦ ∃ i ∈ A, L i (t.1 : ZMod v) + k_t = c) =
        A.image (fun i : ZMod v ↦ c - L i (t.1 : ZMod v)) := by
    ext k_t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    rw [add_comm, ← eq_sub_iff_add_eq, eq_comm]
  rw [heq, Finset.card_image_of_injective _ hinj]

/-- Conditioned on any fixed prefix `past` of slot keys at slots `< t`, every frequency channel
`c₁` and `c₂` is made active at slot `t` by the exact same number of full-session slot-key
streams `x : Fin v → ZMod v`. -/
theorem card_slotKeyStreams_given_past_channel_active_eq {v : ℕ} [NeZero v]
    (L : LatinSquare (ZMod v)) (A : Finset (ZMod v)) (t : Fin v)
    (past : {s : Fin v // s < t} → ZMod v) (c₁ c₂ : ZMod v) :
    (Finset.univ.filter fun x : Fin v → ZMod v ↦
        (∀ s : {s : Fin v // s < t}, x s.1 = past s) ∧
          ∃ i ∈ A, srlsSeq L x i t = c₁).card =
      (Finset.univ.filter fun x : Fin v → ZMod v ↦
        (∀ s : {s : Fin v // s < t}, x s.1 = past s) ∧
          ∃ i ∈ A, srlsSeq L x i t = c₂).card := by
  refine Finset.card_bij (fun x _ ↦ Function.update x t (x t + (c₂ - c₁))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨fun s ↦ ?_, ?_⟩
    · rw [Function.update_of_ne (ne_of_lt s.2)]
      exact hx.1 s
    · rcases hx.2 with ⟨i, hiA, hxc₁⟩
      refine ⟨i, hiA, ?_⟩
      simp only [srlsSeq_apply, Function.update_self] at hxc₁ ⊢
      calc
        L i (t.1 : ZMod v) + (x t + (c₂ - c₁))
          = (L i (t.1 : ZMod v) + x t) + (c₂ - c₁) := by abel
        _ = c₁ + (c₂ - c₁) := by rw [hxc₁]
        _ = c₂ := add_sub_cancel c₁ c₂
  · intro x₁ _ x₂ _ h
    ext s
    rcases eq_or_ne s t with rfl | hst
    · have ht := congr_fun h s
      simp only [Function.update_self] at ht
      exact add_right_cancel ht
    · have hs := congr_fun h s
      simpa [Function.update_of_ne hst] using hs
  · intro y hy
    refine ⟨Function.update y t (y t + (c₁ - c₂)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨fun s ↦ ?_, ?_⟩
      · rw [Function.update_of_ne (ne_of_lt s.2)]
        exact hy.1 s
      · rcases hy.2 with ⟨i, hiA, hyc₂⟩
        refine ⟨i, hiA, ?_⟩
        simp only [srlsSeq_apply, Function.update_self] at hyc₂ ⊢
        calc
          L i (t.1 : ZMod v) + (y t + (c₁ - c₂))
            = (L i (t.1 : ZMod v) + y t) + (c₁ - c₂) := by abel
          _ = c₂ + (c₁ - c₂) := by rw [hyc₂]
          _ = c₁ := add_sub_cancel c₂ c₁
    · ext s
      rcases eq_or_ne s t with rfl | hst
      · simp [add_assoc]
      · simp [Function.update_of_ne hst]

/-- Whenever `3 ≤ v`, every interference budget `w < v` satisfies `w + 1 ≤ (v - 1) ^ v`. -/
theorem add_one_le_pred_pow_self {v w : ℕ} (hv : 3 ≤ v) (hw : w < v) :
    w + 1 ≤ (v - 1) ^ v := by
  have hlt : v < (v - 1) ^ v := Nat.lt_pow_self (by omega)
  omega

/-- **Full-session `(v, v ^ v, v; 1)`-MDS non-identification (`γ v = v`)**: for `2 ≤ v`, any
active sequence set `active` of cardinality `w + 1 ≤ (v - 1) ^ v`, any number of elapsed slots
`t < v`, any single-channel-per-slot eavesdropping schedule `c : Fin v → ZMod v`, and any
candidate sequence `X : Fin v → ZMod v`, there exists an alternative active set
`active' ⊆ ambientZModFHS v` of cardinality `w + 1` with `X ∉ active'` producing the exact same
active/inactive channel observations at every slot `s < t`. -/
theorem ambientZModFHS_full_session_resilience {v w t : ℕ} [NeZero v] (hv : 2 ≤ v)
    {active : Finset (Fin v → ZMod v)} (hcard : active.card = w + 1)
    (hw : w + 1 ≤ (v - 1) ^ v) (ht : t < v) (c : Fin v → ZMod v) (X : Fin v → ZMod v) :
    ∃ active' ⊆ ambientZModFHS v, active'.card = w + 1 ∧ X ∉ active' ∧
      ∀ s : Fin v, s.1 < t →
        ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s)) := by
  by_cases hXa : X ∈ active
  · let sStar : Fin v := ⟨t, ht⟩
    let fiber : Finset (Fin v → ZMod v) := Finset.univ.image (Function.update X sStar)
    by_cases hfib : fiber ⊆ active
    · have hcardZ : 2 ≤ Fintype.card (ZMod v) := by simpa [ZMod.card] using hv
      obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (X sStar)
      let X₂ : Fin v → ZMod v := Function.update X sStar a
      have hX₂_fib : X₂ ∈ fiber := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      have hX₂_ne : X₂ ≠ X := by
        intro hEq
        have := congr_fun hEq sStar
        simp only [X₂, Function.update_self] at this
        exact ha this
      have hX₂_erase : X₂ ∈ active.erase X := Finset.mem_erase.mpr ⟨hX₂_ne, hfib hX₂_fib⟩
      let avoid : Finset (Fin v → ZMod v) :=
        Fintype.piFinset fun s : Fin v ↦
          if s.1 < t then Finset.univ.erase (c s) else Finset.univ
      have havoid_gt : (v - 1) ^ v < avoid.card := by
        rw [Fintype.card_piFinset]
        let g : Fin v → ℕ := fun s ↦
          (if s.1 < t then Finset.univ.erase (c s) else Finset.univ).card
        change (v - 1) ^ v < ∏ s : Fin v, g s
        have hg_eq : ∀ s : Fin v, g s = if s.1 < t then v - 1 else v := by
          intro s
          dsimp [g]
          split_ifs
          · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
          · rw [Finset.card_univ, ZMod.card]
        have hsStar : g sStar = v := by
          rw [hg_eq sStar]
          simp [sStar]
        have hgle : ∀ s ∈ (Finset.univ : Finset (Fin v)).erase sStar, v - 1 ≤ g s := by
          intro s _
          rw [hg_eq s]
          split_ifs <;> omega
        have hpow : (v - 1) ^ v = ∏ _s : Fin v, (v - 1) := by
          simp
        rw [hpow, ← Finset.mul_prod_erase Finset.univ (fun _ ↦ v - 1) (Finset.mem_univ sStar),
          ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ sStar), hsStar]
        have hpos : 0 < ∏ _s ∈ (Finset.univ : Finset (Fin v)).erase sStar, (v - 1) :=
          Finset.prod_pos fun _ _ ↦ by omega
        have hprod_le :
            (∏ _s ∈ (Finset.univ : Finset (Fin v)).erase sStar, (v - 1)) ≤
              ∏ s ∈ (Finset.univ : Finset (Fin v)).erase sStar, g s :=
          Finset.prod_le_prod hgle
        have hlt1 :
            (v - 1) * ∏ _s ∈ (Finset.univ : Finset (Fin v)).erase sStar, (v - 1) <
              v * ∏ _s ∈ (Finset.univ : Finset (Fin v)).erase sStar, (v - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left v hprod_le)
      have hcard_lt : active.card < avoid.card := by omega
      obtain ⟨Z, hZavoid, hZnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨insert Z (active.erase X), fun _ _ ↦ mem_ambientZModFHS _, ?_, ?_, ?_⟩
      · have hZnot_erase : Z ∉ active.erase X := fun h ↦ hZnot (Finset.erase_subset X active h)
        rw [Finset.card_insert_of_notMem hZnot_erase, Finset.card_erase_of_mem hXa, hcard]
        omega
      · rw [Finset.mem_insert]
        rintro (rfl | hmem)
        · exact hZnot hXa
        · exact (Finset.mem_erase.mp hmem).1 rfl
      · intro s hs
        have hZs : Z s ≠ c s := by
          have hmem := (Fintype.mem_piFinset.mp hZavoid) s
          simp only [hs, ↓reduceIte, Finset.mem_erase] at hmem
          exact hmem.1
        have hs_ne : s ≠ sStar := fun hEq ↦ Nat.ne_of_lt hs (congrArg Fin.val hEq)
        constructor
        · rintro ⟨Y, hY, hYs⟩
          rcases Finset.mem_insert.mp hY with rfl | hYerase
          · exact (hZs hYs).elim
          · exact ⟨Y, Finset.erase_subset X active hYerase, hYs⟩
        · rintro ⟨Y, hY, hYs⟩
          rcases eq_or_ne Y X with rfl | hYX
          · refine ⟨X₂, Finset.mem_insert_of_mem hX₂_erase, ?_⟩
            simpa [X₂, Function.update_of_ne hs_ne] using hYs
          · exact ⟨Y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hYX, hY⟩), hYs⟩
    · obtain ⟨X', hX'fib, hX'not⟩ := Finset.not_subset.mp hfib
      obtain ⟨a, _, hX'eq⟩ := Finset.mem_image.mp hX'fib
      refine ⟨insert X' (active.erase X), fun _ _ ↦ mem_ambientZModFHS _, ?_, ?_, ?_⟩
      · have hX'not_erase : X' ∉ active.erase X := fun h ↦ hX'not (Finset.erase_subset X active h)
        rw [Finset.card_insert_of_notMem hX'not_erase, Finset.card_erase_of_mem hXa, hcard]
        omega
      · rw [Finset.mem_insert]
        rintro (hEq | hmem)
        · rw [hEq] at hXa
          exact hX'not hXa
        · exact (Finset.mem_erase.mp hmem).1 rfl
      · intro s hs
        have hs_ne : s ≠ sStar := fun hEq ↦ Nat.ne_of_lt hs (congrArg Fin.val hEq)
        have hX's : X' s = X s := by
          rw [← hX'eq, Function.update_of_ne hs_ne]
        constructor
        · rintro ⟨Y, hY, hYs⟩
          rcases Finset.mem_insert.mp hY with rfl | hYerase
          · exact ⟨X, hXa, hX's ▸ hYs⟩
          · exact ⟨Y, Finset.erase_subset X active hYerase, hYs⟩
        · rintro ⟨Y, hY, hYs⟩
          rcases eq_or_ne Y X with rfl | hYX
          · exact ⟨X', Finset.mem_insert_self X' _, hX's.symm ▸ hYs⟩
          · exact ⟨Y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hYX, hY⟩), hYs⟩
  · exact ⟨active, fun _ _ ↦ mem_ambientZModFHS _, hcard, hXa, fun _ _ ↦ Iff.rfl⟩

/-- For any `3 ≤ v` and any `w < v`, no `(1 / v, 1 / v)`-adaptive jammer can uniquely identify any
candidate sequence `X : Fin v → ZMod v` from `(w + 1)` active sequences in `ambientZModFHS v` at
any elapsed slot count `t < v`. -/
theorem ambientZModFHS_full_session_resilience_of_lt {v w t : ℕ} [NeZero v] (hv : 3 ≤ v)
    {active : Finset (Fin v → ZMod v)} (hcard : active.card = w + 1) (hw : w < v) (ht : t < v)
    (c : Fin v → ZMod v) (X : Fin v → ZMod v) :
    ∃ active' ⊆ ambientZModFHS v, active'.card = w + 1 ∧ X ∉ active' ∧
      ∀ s : Fin v, s.1 < t →
        ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s)) :=
  ambientZModFHS_full_session_resilience (by omega) hcard (add_one_le_pred_pow_self hv hw) ht c X

/-- When all `v` session sequences `srlsFHS L x` are active simultaneously, every frequency channel
is occupied at every time slot, so no slot is ever unlucky (`unluckyCount = 0`). -/
theorem unluckyCount_srlsFHS_eq_zero {v : ℕ} [NeZero v] (L : LatinSquare (ZMod v))
    (x c : Fin v → ZMod v) (t : ℕ) :
    unluckyCount (srlsFHS L x) c t = 0 := by
  rw [unluckyCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _
  rintro ⟨_, hnot⟩
  obtain ⟨i, hi⟩ := (srlsSeq_eval_bijective L x s).surjective (c s)
  exact hnot ⟨srlsSeq L x i, srlsSeq_mem_srlsFHS L x i, hi⟩

/-- Against a full `v`-user `sR-LS` session `srlsFHS L x` inside `ambientZModFHS v` (`2 ≤ v`),
every eavesdropped slot `s < t` (`t ≤ v`) is lucky and the adaptive jammer's search space has
cardinality `v ^ (v - t)` (strictly exceeding `1` whenever `t < v`). -/
theorem card_jammerSearchSpace_ambientZModFHS_srlsFHS {v t : ℕ} [NeZero v] (hv : 2 ≤ v)
    (L : LatinSquare (ZMod v)) (x c : Fin v → ZMod v) (ht : t ≤ v) :
    (jammerSearchSpace (ambientZModFHS v) (srlsFHS L x) c t).card = v ^ (v - t) := by
  have hCode : IsFHSCode v (v ^ v) v (v - v + 1) (ambientZModFHS v) := by
    simpa [Nat.sub_self] using isFHSCode_ambientZModFHS hv
  rw [card_jammerSearchSpace_eq hCode hv (by omega) le_rfl (srlsFHS L x) c ht,
    unluckyCount_srlsFHS_eq_zero, pow_zero, one_mul]

/-- Sharpness of `w + 1 ≤ (v - 1) ^ v` versus `w < v ^ v` in the pure `(v, v ^ v, v; 1)`-MDS code
`ambientZModFHS 3`: for `v = 3` and `w = 17 < 3 ^ 3 = 27`, taking `active` to be the `18` sequences
with `X 0 ≠ 0` and probing `c = 0` at slot `0` collapses
`jammerSearchSpace (ambientZModFHS 3) active 0 1` to `active` in `t = 1 < 3` slot, uniquely
identifying every `X ∈ active`. -/
theorem counterexample_ambientZModFHS_unlucky_gt_pred_pow :
    ∃ (active : Finset (Fin 3 → ZMod 3)) (c X : Fin 3 → ZMod 3),
      active ⊆ ambientZModFHS 3 ∧
      active.card = 17 + 1 ∧
      17 < 3 ^ 3 ∧
      X ∈ active ∧
      jammerSearchSpace (ambientZModFHS 3) active c 1 = active ∧
      ¬ ∃ active' ⊆ ambientZModFHS 3, active'.card = 17 + 1 ∧ X ∉ active' ∧
          ∀ s : Fin 3, s.1 < 1 →
            ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s)) := by
  let active : Finset (Fin 3 → ZMod 3) := (ambientZModFHS 3).filter fun Y ↦ Y 0 ≠ 0
  let c : Fin 3 → ZMod 3 := 0
  let X : Fin 3 → ZMod 3 := fun _ ↦ 1
  have hsub : active ⊆ ambientZModFHS 3 := Finset.filter_subset _ _
  have hcard : active.card = 17 + 1 := by
    change ((Finset.univ : Finset (Fin 3 → ZMod 3)).filter fun Y ↦ Y 0 ≠ 0).card = 18
    decide
  have hX : X ∈ active := by
    simp [active, X]
  have hunlucky0 : ¬ ∃ Y ∈ active, Y 0 = c 0 := by
    rintro ⟨Y, hY, hY0⟩
    exact (Finset.mem_filter.mp hY).2 hY0
  have hsearch : jammerSearchSpace (ambientZModFHS 3) active c 1 = active := by
    ext Z
    have hmem : Z ∈ active ↔ Z ∈ ambientZModFHS 3 ∧ Z 0 ≠ 0 := Finset.mem_filter
    rw [mem_jammerSearchSpace_iff, hmem]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h hZ0
      exact hunlucky0 ((h 0 (by decide)).mp hZ0)
    · intro hZ0 s hs
      have hs0 : s = 0 := Fin.ext (by omega)
      subst hs0
      exact ⟨fun h ↦ (hZ0 h).elim, fun h ↦ (hunlucky0 h).elim⟩
  refine ⟨active, c, X, hsub, hcard, by norm_num, hX, hsearch, ?_⟩
  rintro ⟨active', _, hcard', hXnot, hobs⟩
  have hsub' : active' ⊆ active := by
    intro Z hZ
    refine Finset.mem_filter.mpr ⟨mem_ambientZModFHS Z, fun hZ0 ↦ ?_⟩
    exact hunlucky0 ((hobs 0 (by decide)).mp ⟨Z, hZ, hZ0⟩)
  have heq : active' = active := Finset.eq_of_subset_of_card_le hsub' (by omega)
  exact hXnot (heq ▸ hX)

/-! ### Concrete Non-Degenerate Instantiation (`v = 3`, `LatinSquare.add (ZMod 3)`) -/

/-- Concrete instantiation on `ZMod 3` with the cyclic addition Latin square
`LatinSquare.add (ZMod 3)`: for every slot-key stream `x : Fin 3 → ZMod 3`, the session scheme is
a `(3, 3, 3; 3)`-MDS code achieving worst-case `2`-throughput `1`, while the ambient
`(3, 27, 3; 1)` scheme resists active-sequence identification for all `t < 3` slots and all
`w < 3`. -/
theorem srls_add_zmod_three_instantiation (x : Fin 3 → ZMod 3) :
    IsFHSCode 3 3 3 3 (srlsFHS (LatinSquare.add (ZMod 3)) x) ∧
      worstSchemeThroughput 2 (srlsFHS (LatinSquare.add (ZMod 3)) x) = 1 ∧
      IsFHSCode 3 27 3 1 (ambientZModFHS 3) ∧
      ∀ {w t : ℕ} {active : Finset (Fin 3 → ZMod 3)},
        active.card = w + 1 → w < 3 → t < 3 →
        ∀ (c X : Fin 3 → ZMod 3),
          ∃ active' ⊆ ambientZModFHS 3, active'.card = w + 1 ∧ X ∉ active' ∧
            ∀ s : Fin 3, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s)) := by
  refine ⟨isFHSCode_srlsFHS (by decide) (LatinSquare.add (ZMod 3)) x,
    worstSchemeThroughput_srlsFHS_eq_one (LatinSquare.add (ZMod 3)) x (by decide),
    ?_, fun hcard hw ht c X ↦
      ambientZModFHS_full_session_resilience_of_lt (by decide) hcard hw ht c X⟩
  simpa using isFHSCode_ambientZModFHS (v := 3) (by decide)

end Papers.arxiv_1508_02570
