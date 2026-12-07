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
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constructive Min Set-Cover Solver (`theorem_rooij_search`)

This module extends `PolyTimeSetCover` with a witness-producing bounded-4 Minimum Set Cover
solver `scMinCover` via self-reduction over `scOptBounded4`, and proves the search version of
van Rooij–Bodlaender's Theorem 5.2 (`theorem_rooij_search`).

## Main definitions

* `Papers.arxiv_1503_02920.scNorm4`: normalized bounded-4 root extractor.
* `Papers.arxiv_1503_02920.scOptBounded4`: optimal cover size oracle via `scScheme.run`.
* `Papers.arxiv_1503_02920.scMinCover`: constructive minimum set cover solver returning an explicit
  cover index list `Option (List ℕ)`.

## Main results

* `Papers.arxiv_1503_02920.theorem_rooij_search`: constructs a minimum set cover for bounded-4
  `SetSystem` instances in time `O((129/100)^(0.6|U| + 0.9|C|) * (|enc| + 1)^e)` and polynomial
  space on a multi-tape Turing machine.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Normalized root set system extracted from a `SetSystem` (empty when some set has size `> 4`).
-/
@[expose] def scNorm4 (S : SetSystem) : SetSystem :=
  if S.sets.all (fun A => decide (A.length ≤ 4)) then normalizeSC S else ⟨[], []⟩

@[fun_prop]
private theorem computableInPolyTime_scNorm4 :
    ComputableInPolyTime scNorm4 encSetSystem encSetSystem := by
  unfold scNorm4; fun_prop

private theorem scNorm4_normalized (S : SetSystem) : NormalizedSC (scNorm4 S) := by
  unfold scNorm4
  split_ifs with h
  · exact normalizeSC_normalized fun A hA =>
      decide_eq_true_eq.mp ((List.all_eq_true.mp h) A hA)
  · exact ⟨List.nodup_nil, fun _ hA => by simp at hA⟩

/-- Optimal cover size computed by `scScheme.run` on `scNorm4 S`. -/
@[expose] def scOptBounded4 (S : SetSystem) : Option ℕ :=
  (scScheme.run (fun x => scFuel (scNorm4 x)) scNorm4 S).elim none fun o => o

private theorem scOptBounded4_eq {S : SetSystem} (h4 : ∀ A ∈ S.sets, A.length ≤ 4) :
    scOptBounded4 S = scOpt S := by
  have hall : S.sets.all (fun A => decide (A.length ≤ 4)) = true :=
    List.all_eq_true.mpr fun A hA => decide_eq_true (h4 A hA)
  have hnorm_eq : scNorm4 S = normalizeSC S := by simp [scNorm4, hall]
  unfold scOptBounded4
  rw [scScheme_run_eq scNorm4_normalized S, Option.elim_some, hnorm_eq, normalizeSC_opt]

private noncomputable def cScOptBounded4 :
    NativeCertificate scOptBounded4 encSetSystem (encOption encNat) :=
  (NativeCertificate.ofPolyTime
    (optionElimWithInput (body := fun (_ : Option (Option ℕ)) (o : Option ℕ) => o)
      id' (const none) (snd _ _))).comp
    (scScheme.certificate scScheme_polyTime (NativeCertificate.ofPolyTime scScheme_leaf_polyTime)
      (NativeCertificate.ofPolyTime (computableInPolyTime_scFuel.comp computableInPolyTime_scNorm4))
      (NativeCertificate.ofPolyTime computableInPolyTime_scNorm4))

private theorem cScOptBounded4_factorTime :
    cScOptBounded4.FactorTimePolySpace (fun S => scFuel (scNorm4 S) + 1) := by
  have hrun := scScheme_certificate_factorTime computableInPolyTime_scNorm4 scNorm4_normalized
  have hpost : ComputableInPolyTime
      (fun o : Option (Option ℕ) => o.elim none (fun x => x))
      (encOption (encOption encNat)) (encOption encNat) :=
    optionElimWithInput (body := fun (_ : Option (Option ℕ)) (o : Option ℕ) => o)
      id' (const none) (snd _ _)
  exact hrun.comp_ofPolyTime (fun S => Nat.succ_pos _) hpost

private abbrev SCFindState := (SetSystem × ℕ) × (List ℕ × Option ℕ)

private abbrev encSCFindState : SCFindState ↪ List Bool :=
  encPair (encPair encSetSystem encNat) (encPair (encList encNat) (encOption encNat))

private def scFindInitPost (p : SetSystem × Option ℕ) : SCFindState :=
  if p.1.sets.all (fun A => decide (A.length ≤ 4)) then ((p.1, 0), ([], p.2))
  else ((p.1, 0), ([], none))

private def scFindInit (S : SetSystem) : SCFindState :=
  scFindInitPost (S, scOptBounded4 S)

private def scFindPost (p : SCFindState × Option ℕ) : SCFindState :=
  let st := p.1
  st.2.2.elim st fun kRem =>
    if st.1.1.sets.isEmpty then st
    else
      let A := st.1.1.sets.headD []
      let rest := st.1.1.sets.tail
      if p.2 == some kRem then
        ((⟨st.1.1.ground, rest⟩, st.1.2 + 1), (st.2.1, some kRem))
      else
        ((⟨st.1.1.ground.filter (fun e => decide (e ∉ A)), rest⟩, st.1.2 + 1),
          (st.1.2 :: st.2.1, some (kRem - 1)))

private def scFindStep (st : SCFindState) : SCFindState :=
  scFindPost (st, scOptBounded4 ⟨st.1.1.ground, st.1.1.sets.tail⟩)

private def scFindFinish (st : SCFindState) : Option (List ℕ) :=
  st.2.2.map (fun _ => st.2.1.reverse)

/-- Constructive minimum set cover solver for bounded-4 `SetSystem` instances. -/
def scMinCover (S : SetSystem) : Option (List ℕ) :=
  scFindFinish (scFindStep^[S.sets.length] (scFindInit S))

private theorem scOpt_take_drop_tail {U : List ℕ} {A : List ℕ} {rest : List (List ℕ)} :
    scOpt ⟨U.filter (fun e => decide (e ∉ A)), rest⟩ =
      scOpt (scTakeSet ⟨U, A :: rest⟩ A) := by
  have herase : (A :: rest).erase A = rest := List.erase_cons_head A rest
  refine (scOpt_eq_map_add (T := scTakeSet ⟨U, A :: rest⟩ A) (d := 0)
    (fun sub hsub => ?_) (fun sub' hsub' => ?_)).trans ?_
  · refine ⟨sub.map (fun B => B.filter (fun e => decide (e ∉ A))), ⟨fun B' hB' => ?_, ?_⟩,
      by simp⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [scTakeSet_sets, herase]
      exact List.mem_map.mpr ⟨B, hsub.1 B hB, rfl⟩
    · intro u hu
      rw [scTakeSet_ground, List.mem_filter, decide_eq_true_eq] at hu
      obtain ⟨B, hB, huB⟩ := hsub.2 u (List.mem_filter.mpr ⟨hu.1, decide_eq_true hu.2⟩)
      exact ⟨B.filter (fun e => decide (e ∉ A)), List.mem_map.mpr ⟨B, hB, rfl⟩,
        List.mem_filter.mpr ⟨huB, decide_eq_true hu.2⟩⟩
  · have haux : ∀ l : List (List ℕ),
        (∀ B' ∈ l, B' ∈ (scTakeSet ⟨U, A :: rest⟩ A).sets) →
        ∃ sub : List (List ℕ), (∀ B ∈ sub, B ∈ rest) ∧ sub.length ≤ l.length ∧
          ∀ u, (∃ B' ∈ l, u ∈ B') → ∃ B ∈ sub, u ∈ B := fun l => by
      induction l with
      | nil =>
        intro _; exact ⟨[], fun _ h => by simp at h, le_rfl, fun _ ⟨_, h, _⟩ => by simp at h⟩
      | cons B' r ih =>
        intro hl
        have hB' := hl B' List.mem_cons_self
        rw [scTakeSet_sets, herase, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        obtain ⟨subr, hsubr1, hsubr2, hsubr3⟩ := ih (fun X hX => hl X (List.mem_cons_of_mem _ hX))
        refine ⟨B :: subr, fun X hX => ?_, by simp; omega, fun u ⟨X, hX, huX⟩ => ?_⟩
        · rcases List.mem_cons.mp hX with rfl | hX
          · exact hB
          · exact hsubr1 X hX
        · rcases List.mem_cons.mp hX with rfl | hX
          · exact ⟨B, List.mem_cons_self, List.mem_of_mem_filter huX⟩
          · obtain ⟨Y, hY, huY⟩ := hsubr3 u ⟨X, hX, huX⟩
            exact ⟨Y, List.mem_cons_of_mem _ hY, huY⟩
    obtain ⟨sub, hsub1, hsub2, hsub3⟩ := haux sub' hsub'.1
    refine ⟨sub, ⟨hsub1, fun u hu => ?_⟩, by omega⟩
    obtain ⟨B', hB', huB'⟩ := hsub'.2 u hu
    exact hsub3 u ⟨B', hB', huB'⟩
  · cases scOpt (scTakeSet ⟨U, A :: rest⟩ A) <;> simp

/-- Exact specification of `scMinCover` on any bounded-4 `SetSystem`: returns `none` iff
uncoverable, and otherwise returns a duplicate-free minimum set cover index list. -/
theorem scMinCover_spec (S₀ : SetSystem) (h4 : ∀ A ∈ S₀.sets, A.length ≤ 4) :
    match scMinCover S₀ with
    | none => ¬ S₀.Coverable
    | some I => S₀.Coverable ∧ S₀.isCoverList I = true ∧ I.Nodup ∧ I.length = S₀.optCoverSize := by
  by_cases hcov0 : S₀.Coverable
  · have hall : S₀.sets.all (fun A => decide (A.length ≤ 4)) = true :=
      List.all_eq_true.mpr fun A hA => decide_eq_true (h4 A hA)
    have hopt0 : scOptBounded4 S₀ = some S₀.optCoverSize := by
      rw [scOptBounded4_eq h4, scOpt_eq_some_iff]
      exact ⟨hcov0, rfl⟩
    have hinit : scFindInit S₀ = ((S₀, 0), ([], some S₀.optCoverSize)) := by
      simp [scFindInit, scFindInitPost, hall, hopt0]
    have hinv : ∀ j ≤ S₀.sets.length,
        let st := scFindStep^[j] (scFindInit S₀)
        st.1.2 = j ∧
        st.1.1.sets = S₀.sets.drop j ∧
        (∀ e ∈ st.1.1.ground, e ∈ S₀.ground) ∧
        st.1.1.ground.length ≤ S₀.ground.length ∧
        (∀ u ∈ S₀.ground, u ∈ st.1.1.ground ∨
          ∃ i ∈ st.2.1, ∃ hi : i < S₀.sets.length, u ∈ S₀.sets[i]'hi) ∧
        (∀ i ∈ st.2.1, i < j) ∧
        st.2.1.Nodup ∧
        st.1.1.Coverable ∧
        st.2.2 = some st.1.1.optCoverSize ∧
        st.2.1.length + st.1.1.optCoverSize = S₀.optCoverSize := fun j => by
      induction j with
      | zero =>
        intro _
        rw [Function.iterate_zero_apply, hinit]
        refine ⟨rfl, by simp, fun _ h => h, le_rfl, fun u hu => Or.inl hu,
          fun _ h => by simp at h, List.nodup_nil, hcov0, rfl, by simp⟩
      | succ j ih =>
        intro hj
        obtain ⟨hidx, hsets, hsubU, hlenU, hcovU, hlt, hnd, hcovJ, hrem, hsum⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        set st := scFindStep^[j] (scFindInit S₀)
        have hjlt : j < S₀.sets.length := by omega
        have hdrop : S₀.sets.drop j = S₀.sets[j] :: S₀.sets.drop (j + 1) :=
          List.drop_eq_getElem_cons hjlt
        set A := S₀.sets[j]
        set rest := S₀.sets.drop (j + 1)
        have hst_sets : st.1.1.sets = A :: rest := hsets.trans hdrop
        have h4_cur : ∀ B ∈ st.1.1.sets, B.length ≤ 4 := fun (B : List ℕ) hB =>
          h4 B (List.mem_of_mem_drop (hsets ▸ hB))
        have h4_drop : ∀ B ∈ rest, B.length ≤ 4 := fun B hB =>
          h4_cur B (by rw [hst_sets]; exact List.mem_cons_of_mem _ hB)
        have hopt_cur : scOpt st.1.1 = some st.1.1.optCoverSize :=
          scOpt_eq_some_iff.mpr ⟨hcovJ, rfl⟩
        have hbranch : scOpt st.1.1 =
            optionMin ((scOpt (scTakeSet st.1.1 A)).map (· + 1))
              ((scOpt (scDropSet st.1.1 A)).map (· + 0)) :=
          scBranch_opt_general (A := A) (by rw [hst_sets]; exact List.mem_cons_self)
        have hdrop_eq : scDropSet st.1.1 A = ⟨st.1.1.ground, rest⟩ := by
          have hg : (scDropSet st.1.1 A).ground = st.1.1.ground := scDropSet_ground _ _
          have hs : (scDropSet st.1.1 A).sets = rest := by
            rw [scDropSet_sets, hst_sets, List.erase_cons_head]
          cases h : scDropSet st.1.1 A with
          | mk g s => simp only [h] at hg hs; subst hg hs; rfl
        have htail_eq : st.1.1.sets.tail = rest := by simp [hst_sets]
        have hdrop_opt : scOptBounded4 ⟨st.1.1.ground, st.1.1.sets.tail⟩ =
            scOpt ⟨st.1.1.ground, rest⟩ := by
          rw [htail_eq, scOptBounded4_eq h4_drop]
        have hstep_unfold : scFindStep st =
            if (scOpt ⟨st.1.1.ground, rest⟩ == some st.1.1.optCoverSize) then
              ((⟨st.1.1.ground, rest⟩, st.1.2 + 1), (st.2.1, some st.1.1.optCoverSize))
            else
              ((⟨st.1.1.ground.filter (fun e => decide (e ∉ A)), rest⟩, st.1.2 + 1),
                (st.1.2 :: st.2.1, some (st.1.1.optCoverSize - 1))) := by
          unfold scFindStep scFindPost
          dsimp only
          rw [hrem, hdrop_opt]
          simp only [Option.elim_some, hst_sets, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons]
        rw [hstep_unfold]
        split_ifs with htake
        · simp only [beq_iff_eq] at htake
          have hcov_drop : (⟨st.1.1.ground, rest⟩ : SetSystem).Coverable ∧
              (⟨st.1.1.ground, rest⟩ : SetSystem).optCoverSize = st.1.1.optCoverSize :=
            scOpt_eq_some_iff.mp htake
          dsimp only
          refine ⟨by omega, rfl, hsubU, hlenU, hcovU, fun i hi => by have := hlt i hi; omega,
            hnd, hcov_drop.1, by rw [hcov_drop.2], by rw [hcov_drop.2]; exact hsum⟩
        · simp only [beq_iff_eq] at htake
          have htake_eq : scOpt ⟨st.1.1.ground.filter (fun e => decide (e ∉ A)), rest⟩ =
              scOpt (scTakeSet st.1.1 A) := by
            calc scOpt ⟨st.1.1.ground.filter (fun e => decide (e ∉ A)), rest⟩
                = scOpt (scTakeSet ⟨st.1.1.ground, A :: rest⟩ A) := scOpt_take_drop_tail
              _ = scOpt (scTakeSet st.1.1 A) := by
                have heq : (⟨st.1.1.ground, A :: rest⟩ : SetSystem) = st.1.1 := by
                  rcases h : st.1.1 with ⟨U₀, S₀s⟩
                  simp only [h] at hst_sets ⊢
                  rw [hst_sets]
                rw [heq]
          have hnot_lt : ¬ ∃ c, scOpt ⟨st.1.1.ground, rest⟩ = some c ∧ c ≤ st.1.1.optCoverSize := by
            rintro ⟨c, hc, hcle⟩
            obtain ⟨hcovD, rfl⟩ := scOpt_eq_some_iff.mp hc
            have hle_cur :
                st.1.1.optCoverSize ≤ (⟨st.1.1.ground, rest⟩ : SetSystem).optCoverSize := by
              obtain ⟨C, hC, _⟩ := SetSystem.exists_isCover_optCoverSize hcovD
              have hC_list := (optCoverSize_le_iff_exists_list ⟨st.1.1.ground, rest⟩ C.card).mp
                ⟨hcovD, SetSystem.optCoverSize_le hC⟩
              obtain ⟨sub, hsub, _⟩ := hC_list
              have hsub_cur : IsSetCover st.1.1 sub := ⟨fun B hB => by
                rw [hst_sets]; exact List.mem_cons_of_mem _ (hsub.1 B hB), hsub.2⟩
              have := (optCoverSize_le_iff_exists_list st.1.1 sub.length).mpr
                ⟨sub, hsub_cur, le_rfl⟩
              omega
            have heq : (⟨st.1.1.ground, rest⟩ : SetSystem).optCoverSize = st.1.1.optCoverSize := by
              omega
            exact htake (heq ▸ hc)
          have htake_opt : scOpt (scTakeSet st.1.1 A) = some (st.1.1.optCoverSize - 1) ∧
              1 ≤ st.1.1.optCoverSize := by
            rw [hopt_cur, hdrop_eq] at hbranch
            cases hst : scOpt (scTakeSet st.1.1 A) with
            | none =>
              rw [hst] at hbranch
              cases hsd : scOpt ⟨st.1.1.ground, rest⟩ with
              | none => rw [hsd] at hbranch; cases hbranch
              | some c =>
                rw [hsd] at hbranch
                simp only [Option.map_none, Option.map_some, Nat.add_zero] at hbranch
                rw [optionMin_none_left] at hbranch
                have heq : st.1.1.optCoverSize = c := Option.some.inj hbranch
                exact absurd ⟨c, hsd, heq.ge⟩ hnot_lt
            | some d =>
              rw [hst] at hbranch
              cases hsd : scOpt ⟨st.1.1.ground, rest⟩ with
              | none =>
                rw [hsd] at hbranch
                simp only [Option.map_some, Option.map_none] at hbranch
                rw [optionMin_none_right] at hbranch
                have hd_eq : st.1.1.optCoverSize = d + 1 := Option.some.inj hbranch
                exact ⟨congrArg some (by omega), by omega⟩
              | some c =>
                rw [hsd] at hbranch
                simp only [Option.map_some, Nat.add_zero] at hbranch
                rw [optionMin_some_some] at hbranch
                have hmin : st.1.1.optCoverSize = min (d + 1) c := Option.some.inj hbranch
                have hc_gt : st.1.1.optCoverSize < c := by
                  by_contra hle
                  exact hnot_lt ⟨c, hsd, by omega⟩
                have hd_eq : d + 1 = st.1.1.optCoverSize := by omega
                exact ⟨congrArg some (by omega), by omega⟩
          have htake_cov :
              (⟨st.1.1.ground.filter (fun e => decide (e ∉ A)), rest⟩ : SetSystem).Coverable ∧
              (⟨st.1.1.ground.filter (fun e => decide (e ∉ A)), rest⟩ : SetSystem).optCoverSize =
                st.1.1.optCoverSize - 1 :=
            scOpt_eq_some_iff.mp (htake_eq.trans htake_opt.1)
          dsimp only
          refine ⟨by omega, rfl, fun e he => hsubU e (List.mem_of_mem_filter he),
            (List.length_filter_le _ _).trans hlenU, fun u hu => ?_, fun i hi => ?_,
            List.nodup_cons.mpr ⟨fun hm => by have := hlt st.1.2 hm; omega, hnd⟩,
            htake_cov.1, by rw [htake_cov.2], by
              simp only [List.length_cons, htake_cov.2]; omega⟩
          · rcases hcovU u hu with huG | ⟨i, hi, hilt, hui⟩
            · by_cases huA : u ∈ A
              · exact Or.inr ⟨j, hidx ▸ List.mem_cons_self, hjlt, huA⟩
              · exact Or.inl (List.mem_filter.mpr ⟨huG, decide_eq_true huA⟩)
            · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hilt, hui⟩
          · rcases List.mem_cons.mp hi with rfl | hi
            · omega
            · have := hlt i hi; omega
    obtain ⟨_, hsets, _, _, hcovU, hlt, hnd, hcovEnd, hrem, hsum⟩ := hinv S₀.sets.length le_rfl
    have hsets_nil : (scFindStep^[S₀.sets.length] (scFindInit S₀)).1.1.sets = [] := by
      rw [hsets, List.drop_length]
    have hground_nil : (scFindStep^[S₀.sets.length] (scFindInit S₀)).1.1.ground = [] := by
      by_contra hne
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨sub, hsub⟩ := (coverable_iff_exists_list _).mp hcovEnd
      obtain ⟨B, hB, _⟩ := hsub.2 u hu
      have hB' := hsub.1 B hB
      rw [hsets_nil] at hB'
      simp at hB'
    have hopt_end : (scFindStep^[S₀.sets.length] (scFindInit S₀)).1.1.optCoverSize = 0 := by
      by_contra hne
      have hle := SetSystem.optCoverSize_le
        (S := (scFindStep^[S₀.sets.length] (scFindInit S₀)).1.1)
        (C := ∅) (fun u hu => by rw [hground_nil] at hu; simp at hu)
      simp at hle; omega
    unfold scMinCover scFindFinish
    rw [hrem]
    dsimp only [Option.map_some]
    refine ⟨hcov0, ?_, List.nodup_reverse.mpr hnd, by simp only [List.length_reverse]; omega⟩
    rw [SetSystem.isCoverList_eq_true_iff]
    refine ⟨fun i hi => hlt i (List.mem_reverse.mp hi), fun u hu => ?_⟩
    rcases hcovU u hu with huG | ⟨i, hi, hilt, hui⟩
    · rw [hground_nil] at huG; simp at huG
    · exact ⟨i, List.mem_reverse.mpr hi, hilt, hui⟩
  · have hall : S₀.sets.all (fun A => decide (A.length ≤ 4)) = true :=
      List.all_eq_true.mpr fun A hA => decide_eq_true (h4 A hA)
    have hopt0 : scOptBounded4 S₀ = none := by
      rw [scOptBounded4_eq h4, scOpt_eq_none_iff]; exact hcov0
    have hinit : scFindInit S₀ = ((S₀, 0), ([], none)) := by
      simp [scFindInit, scFindInitPost, hall, hopt0]
    have hnone_fix : ∀ j, (scFindStep^[j] ((S₀, 0), ([], none))).2.2 = none := fun j => by
      have hfix : scFindStep ((S₀, 0), ([], none)) = ((S₀, 0), ([], none)) := by
        simp [scFindStep, scFindPost]
      rw [Function.iterate_fixed hfix j]
    unfold scMinCover scFindFinish
    rw [hinit, hnone_fix]
    exact hcov0

/-- Integer time factor bounding `scMinCover` on `S`: `4 * (⌊394^M / 393^M⌋ + 1) + 1` where
`M = 60 * |U| + 90 * |𝒞|`. -/
@[expose] def scFactorBound (S : SetSystem) : ℕ :=
  4 * (394 ^ (60 * S.ground.length + 90 * S.sets.length) /
    393 ^ (60 * S.ground.length + 90 * S.sets.length) + 1) + 1

/-- Factored-time, polynomial-space Turing-machine certificate for `scMinCover`. -/
theorem exists_scMinCover_factorTime :
    ∃ c : NativeCertificate scMinCover encSetSystem (encOption (encList encNat)),
      c.FactorTimePolySpace scFactorBound := by
  have hcurDrop : ComputableInPolyTime
      (fun st : SCFindState => (⟨st.1.1.ground, st.1.1.sets.tail⟩ : SetSystem))
      encSCFindState encSetSystem := by
    fun_prop
  have hinitPost : ComputableInPolyTime scFindInitPost
      (encPair encSetSystem (encOption encNat)) encSCFindState := by
    have hcond : ComputableInPolyTime
        (fun p : SetSystem × Option ℕ => p.1.sets.all (fun A => decide (A.length ≤ 4)))
        (encPair encSetSystem (encOption encNat)) encBool := by fun_prop
    have hyes : ComputableInPolyTime
        (fun p : SetSystem × Option ℕ => ((p.1, (0 : ℕ)), (([] : List ℕ), p.2)))
        (encPair encSetSystem (encOption encNat)) encSCFindState := by fun_prop
    have hno : ComputableInPolyTime
        (fun p : SetSystem × Option ℕ => ((p.1, (0 : ℕ)), (([] : List ℕ), (none : Option ℕ))))
        (encPair encSetSystem (encOption encNat)) encSCFindState := by fun_prop
    exact (ComputableInPolyTime.ite hcond hyes hno).of_enc_eq fun p => by
      unfold scFindInitPost; split_ifs <;> rfl
  have hfindPost : ComputableInPolyTime scFindPost
      (encPair encSCFindState (encOption encNat)) encSCFindState := by
    let eIn := encPair encSCFindState (encOption encNat)
    let eWithK := encPair eIn encNat
    have hbody_k : ComputableInPolyTime
        (fun q : (SCFindState × Option ℕ) × ℕ =>
          if q.1.1.1.1.sets.isEmpty then q.1.1
          else
            if q.1.2 == some q.2 then
              ((⟨q.1.1.1.1.ground, q.1.1.1.1.sets.tail⟩, q.1.1.1.2 + 1),
                (q.1.1.2.1, some q.2))
            else
              ((⟨q.1.1.1.1.ground.filter (fun e => decide (e ∉ q.1.1.1.1.sets.headD [])),
                  q.1.1.1.1.sets.tail⟩, q.1.1.1.2 + 1),
                (q.1.1.1.2 :: q.1.1.2.1, some (q.2 - 1))))
        eWithK encSCFindState := by
      have hcond_emp : ComputableInPolyTime
          (fun q : (SCFindState × Option ℕ) × ℕ => q.1.1.1.1.sets.isEmpty) eWithK encBool := by
        fun_prop
      have hcond_eq : ComputableInPolyTime
          (fun q : (SCFindState × Option ℕ) × ℕ => q.1.2 == some q.2) eWithK encBool := by
        fun_prop
      have hbranch_eq : ComputableInPolyTime
          (fun q : (SCFindState × Option ℕ) × ℕ =>
            ((⟨q.1.1.1.1.ground, q.1.1.1.1.sets.tail⟩, q.1.1.1.2 + 1), (q.1.1.2.1, some q.2)))
          eWithK encSCFindState := by
        have h1 : ComputableInPolyTime
            (fun q : (SCFindState × Option ℕ) × ℕ => q.1.1.1.2 + 1) eWithK encNat :=
          binary_add' (by fun_prop) (const 1)
        fun_prop
      have hbranch_ne : ComputableInPolyTime
          (fun q : (SCFindState × Option ℕ) × ℕ =>
            ((⟨q.1.1.1.1.ground.filter (fun e => decide (e ∉ q.1.1.1.1.sets.headD [])),
                q.1.1.1.1.sets.tail⟩, q.1.1.1.2 + 1),
              (q.1.1.1.2 :: q.1.1.2.1, some (q.2 - 1))))
          eWithK encSCFindState := by
        have hground : ComputableInPolyTime
            (fun q : (SCFindState × Option ℕ) × ℕ =>
              q.1.1.1.1.ground.filter (fun e => decide (e ∉ q.1.1.1.1.sets.headD [])))
            eWithK (encList encNat) := by
          apply filterWithInput (by fun_prop)
          fun_prop
        have h1 : ComputableInPolyTime
            (fun q : (SCFindState × Option ℕ) × ℕ => q.1.1.1.2 + 1) eWithK encNat :=
          binary_add' (by fun_prop) (const 1)
        have h2 : ComputableInPolyTime
            (fun q : (SCFindState × Option ℕ) × ℕ => q.2 - 1) eWithK encNat :=
          binary_sub' (by fun_prop) (const 1)
        fun_prop
      exact ComputableInPolyTime.ite hcond_emp (by fun_prop)
        (ComputableInPolyTime.ite hcond_eq hbranch_eq hbranch_ne)
    have hval_opt : ComputableInPolyTime (fun p : SCFindState × Option ℕ => p.1.2.2)
        eIn (encOption encNat) := by fun_prop
    have hopt := optionElimWithInput
      (body := fun (p : SCFindState × Option ℕ) (kRem : ℕ) =>
        if p.1.1.1.sets.isEmpty then p.1
        else
          if p.2 == some kRem then
            ((⟨p.1.1.1.ground, p.1.1.1.sets.tail⟩, p.1.1.2 + 1), (p.1.2.1, some kRem))
          else
            ((⟨p.1.1.1.ground.filter (fun e => decide (e ∉ p.1.1.1.sets.headD [])),
                p.1.1.1.sets.tail⟩, p.1.1.2 + 1), (p.1.1.2 :: p.1.2.1, some (kRem - 1))))
      hval_opt (fst (encSCFindState) (encOption encNat)) hbody_k
    refine hopt.of_enc_eq fun p => congrArg _ ?_
    unfold scFindPost
    rcases h : p.1.2.2 with _ | kRem <;> simp [h]
  have hfinish : ComputableInPolyTime scFindFinish encSCFindState (encOption (encList encNat)) := by
    have hvalFin : ComputableInPolyTime (fun st : SCFindState => st.2.2)
        encSCFindState (encOption encNat) :=
      (snd (encList encNat) (encOption encNat)).comp
        (snd (encPair encSetSystem encNat) (encPair (encList encNat) (encOption encNat)))
    have hbodyFin : ComputableInPolyTime (fun q : SCFindState × ℕ => some q.1.2.1.reverse)
        (encPair encSCFindState encNat) (encOption (encList encNat)) :=
      (optionSome (encList encNat)).comp
        ((listReverse encNat).comp
          ((fst (encList encNat) (encOption encNat)).comp
            ((snd (encPair encSetSystem encNat)
              (encPair (encList encNat) (encOption encNat))).comp
              (fst encSCFindState encNat))))
    have hopt := optionElimWithInput
      (body := fun (st : SCFindState) (_ : ℕ) => some st.2.1.reverse)
      hvalFin (const none) hbodyFin
    refine hopt.of_enc_eq fun st => congrArg _ ?_
    unfold scFindFinish
    cases st.2.2 <;> rfl
  let cInit : NativeCertificate scFindInit encSetSystem encSCFindState :=
    ((NativeCertificate.ofPolyTime hinitPost).comp
      ((NativeCertificate.ofPolyTime (id' (encIn := encSetSystem))).prod cScOptBounded4)).congr
      fun _ => rfl
  let cStep : NativeCertificate scFindStep encSCFindState encSCFindState :=
    ((NativeCertificate.ofPolyTime hfindPost).comp
      ((NativeCertificate.ofPolyTime (id' (encIn := encSCFindState))).prod
        (cScOptBounded4.comp (NativeCertificate.ofPolyTime hcurDrop)))).congr
      fun _ => rfl
  have hCount : ComputableInPolyTime (fun S : SetSystem => S.sets.length) encSetSystem encNat :=
    unary_to_binary.comp ((length_list (encList encNat)).comp (by fun_prop))
  let cLoop := NativeCertificate.iterate (NativeCertificate.ofPolyTime hCount) cInit cStep
  let cSolve : NativeCertificate scMinCover encSetSystem (encOption (encList encNat)) :=
    ((NativeCertificate.ofPolyTime hfinish).comp cLoop).congr fun _ => rfl
  let Ksc : SetSystem → ℕ := scFactorBound
  have hKsc_ge1 : ∀ S, 1 ≤ Ksc S := fun _ => Nat.le_add_left _ _
  have hKsc_of_sub : ∀ {S₀ T : SetSystem},
      T.ground.length ≤ S₀.ground.length → T.sets.length ≤ S₀.sets.length →
      scFuel (scNorm4 T) + 1 ≤ 2 * Ksc S₀ := fun {S₀ T} hg hs => by
    have hM : scMeasure (scNorm4 T) ≤ 60 * S₀.ground.length + 90 * S₀.sets.length := by
      have h1 := scMeasure_le (scNorm4 T)
      have hg' : (scNorm4 T).ground.length ≤ T.ground.length := by
        unfold scNorm4; split_ifs
        · exact (normalizeSC_bounds T).1
        · exact Nat.zero_le _
      have hs' : (scNorm4 T).sets.length ≤ T.sets.length := by
        unfold scNorm4; split_ifs
        · exact (normalizeSC_bounds T).2.1.le
        · exact Nat.zero_le _
      omega
    have hpow_le : scBase ^ scMeasure (scNorm4 T) ≤
        scBase ^ (60 * S₀.ground.length + 90 * S₀.sets.length) :=
      pow_le_pow_right₀ scBase_gt_one.le hM
    have hfuel_le := scFuel_le (scNorm4 T)
    have hK_ge : 4 * scBase ^ (60 * S₀.ground.length + 90 * S₀.sets.length) + 1 ≤
        ((Ksc S₀ : ℕ) : ℝ) := by
      set M := 60 * S₀.ground.length + 90 * S₀.sets.length
      have hdiv : scBase ^ M < ((394 ^ M / 393 ^ M + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((393 ^ M : ℕ) : ℝ) := by positivity
        have hmul : 394 ^ M < (394 ^ M / 393 ^ M + 1) * 393 ^ M := by
          have := Nat.lt_div_mul_add (a := 394 ^ M) (b := 393 ^ M)
            (Nat.pow_pos (by omega : 0 < 393))
          linarith
        have hmulR :
            ((394 ^ M : ℕ) : ℝ) < ((394 ^ M / 393 ^ M + 1 : ℕ) : ℝ) * ((393 ^ M : ℕ) : ℝ) := by
          exact_mod_cast hmul
        have hdivR :
            ((394 ^ M : ℕ) : ℝ) / ((393 ^ M : ℕ) : ℝ) < ((394 ^ M / 393 ^ M + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ hpos).mpr hmulR
        have hb : scBase ^ M = ((394 ^ M : ℕ) : ℝ) / ((393 ^ M : ℕ) : ℝ) := by
          rw [scBase_eq_rat, div_pow]; push_cast; rfl
        exact hb.symm ▸ hdivR
      have hK_eq : ((Ksc S₀ : ℕ) : ℝ) = 4 * ((394 ^ M / 393 ^ M + 1 : ℕ) : ℝ) + 1 := by
        change ((4 * (394 ^ M / 393 ^ M + 1) + 1 : ℕ) : ℝ) = _
        push_cast; rfl
      linarith
    have hR : ((scFuel (scNorm4 T) + 1 : ℕ) : ℝ) ≤ ((2 * Ksc S₀ : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  have hcInitFT : cInit.FactorTimePolySpace Ksc := by
    have hbase := cScOptBounded4_factorTime
    have hpair := ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encSetSystem))).mono
      fun S => Nat.succ_pos (scFuel (scNorm4 S))).prod_same hbase
    have hcomp := hpair.comp_ofPolyTime (fun S => Nat.succ_pos _) hinitPost
    exact hcomp.mono_const 2 fun S => hKsc_of_sub le_rfl le_rfl
  have hcStepFT :
      cStep.FactorTimePolySpace
        (fun st => scFuel (scNorm4 ⟨st.1.1.ground, st.1.1.sets.tail⟩) + 1) := by
    have hsub := cScOptBounded4_factorTime.comp_polyPre hcurDrop (fun _ => Nat.succ_pos _)
    have hpair := ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encSCFindState))).mono
      fun st => Nat.succ_pos _).prod_same hsub
    exact hpair.comp_ofPolyTime (fun _ => Nat.succ_pos _) hfindPost
  obtain ⟨CS, dS, hCS⟩ := hcStepFT
  obtain ⟨CI, dI, hCI⟩ := hcInitFT
  obtain ⟨cN, dN, hCN⟩ := (NativeCertificate.ofPolyTime_isPolynomial hCount).1.exists_le
  obtain ⟨cNS, dNS, hCNS⟩ := (NativeCertificate.ofPolyTime_isPolynomial hCount).2.exists_le
  obtain ⟨cFT, dFT, hFT⟩ := (NativeCertificate.ofPolyTime_isPolynomial hfinish).1.exists_le
  obtain ⟨cFS, dFS, hFS⟩ := (NativeCertificate.ofPolyTime_isPolynomial hfinish).2.exists_le
  have hnat_le : ∀ n : ℕ, (encNat n).length ≤ n := fun n => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hstate_inv : ∀ (S₀ : SetSystem) (j : ℕ), j ≤ S₀.sets.length →
      let st := scFindStep^[j] (scFindInit S₀)
      st.1.1.ground.length ≤ S₀.ground.length ∧
      st.1.1.sets.length ≤ S₀.sets.length ∧
      (encSCFindState st).length ≤ 10 * ((encSetSystem S₀).length + 1) ^ 2 + 20 := by
    intro S₀ j hj
    have hinv_step : ∀ j ≤ S₀.sets.length,
        let st := scFindStep^[j] (scFindInit S₀)
        st.1.2 ≤ j ∧
        (∀ e ∈ st.1.1.ground, e ∈ S₀.ground) ∧
        st.1.1.ground.Sublist S₀.ground ∧
        st.1.1.sets.Sublist S₀.sets ∧
        (∀ i ∈ st.2.1, i ≤ S₀.sets.length) ∧
        st.2.1.length ≤ j ∧
        (∀ c, st.2.2 = some c → c ≤ S₀.sets.length) := fun j => by
      induction j with
      | zero =>
        intro _
        rw [Function.iterate_zero_apply]
        unfold scFindInit scFindInitPost
        split_ifs with hall
        · refine ⟨Nat.zero_le _, fun _ h => h, List.Sublist.refl _, List.Sublist.refl _,
            fun _ h => by simp at h, le_rfl, fun c hc => ?_⟩
          have hsc : scOptBounded4 S₀ = some c := hc
          have hnorm_eq : scNorm4 S₀ = normalizeSC S₀ := by
            simp only [scNorm4, hall, ↓reduceIte]
          unfold scOptBounded4 at hsc
          rw [scScheme_run_eq scNorm4_normalized S₀, Option.elim_some, hnorm_eq,
            normalizeSC_opt] at hsc
          exact scOpt_le_sets_length S₀ hsc
        · exact ⟨Nat.zero_le _, fun _ h => h, List.Sublist.refl _, List.Sublist.refl _,
            fun _ h => by simp at h, le_rfl, fun _ h => by cases h⟩
      | succ j ih =>
        intro hj
        obtain ⟨hidx, hsubU, hsubl, hsets, hmem, hlen, hopt⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        set st := scFindStep^[j] (scFindInit S₀)
        cases ho : st.2.2 with
        | none =>
          simp only [scFindStep, scFindPost, ho, Option.elim_none]
          exact ⟨Nat.le_succ_of_le hidx, hsubU, hsubl, hsets, hmem,
            Nat.le_succ_of_le hlen, fun c hc => by cases hc⟩
        | some kRem =>
          cases hs : st.1.1.sets with
          | nil =>
            simp only [scFindStep, scFindPost, ho, Option.elim_some, hs, List.isEmpty_nil,
              ↓reduceIte]
            exact ⟨Nat.le_succ_of_le hidx, hsubU, hsubl, List.nil_sublist S₀.sets, hmem,
              Nat.le_succ_of_le hlen, fun c hc => by
              rw [Option.some.injEq] at hc; subst hc; exact hopt _ ho⟩
          | cons A rest =>
            simp only [scFindStep, scFindPost, ho, Option.elim_some, hs, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            have hrest_sub : rest.Sublist S₀.sets :=
              (List.sublist_cons_self A rest).trans (hs ▸ hsets)
            split_ifs
            · dsimp only
              refine ⟨by omega, hsubU, hsubl, hrest_sub, hmem, by omega, fun c hc => by
                rw [Option.some.injEq] at hc; subst hc; exact hopt _ ho⟩
            · dsimp only
              refine ⟨by omega, fun e he => hsubU e (List.mem_of_mem_filter he),
                (List.filter_sublist).trans hsubl, hrest_sub, fun i hi => ?_,
                by simp only [List.length_cons]; omega, fun c hc => ?_⟩
              · rcases List.mem_cons.mp hi with rfl | hi
                · omega
                · exact hmem i hi
              · rw [Option.some.injEq] at hc; subst hc; exact (Nat.sub_le _ _).trans (hopt _ ho)
    obtain ⟨hidx, _, hsubl, hsets, hmem, hlen, hopt⟩ := hinv_step j hj
    set st := scFindStep^[j] (scFindInit S₀)
    have hsets_len : st.1.1.sets.length ≤ S₀.sets.length := hsets.length_le
    have hg_enc : (encList encNat st.1.1.ground).length ≤ (encList encNat S₀.ground).length :=
      length_encList_sublist encNat hsubl
    have hs_enc : (encNatSetList st.1.1.sets).length ≤ (encNatSetList S₀.sets).length :=
      length_encList_sublist (encList encNat) hsets
    have hS0_s : (encNatSetList S₀.sets).length ≤ (encSetSystem S₀).length := by
      simp only [encSetSystem_apply, encSetSystemFields]
      exact length_le_encPair_right (encList encNat) encNatSetList (S₀.ground, S₀.sets)
    have hsets_le_L : S₀.sets.length ≤ (encSetSystem S₀).length :=
      (length_le_length_encList (encList encNat) S₀.sets).trans hS0_s
    have hidx_enc : (encNat st.1.2).length ≤ (encSetSystem S₀).length + 1 :=
      (hnat_le st.1.2).trans (hidx.trans (hj.trans (hsets_le_L.trans (Nat.le_succ _))))
    have hchosen_enc : (encList encNat st.2.1).length ≤
        S₀.sets.length * (2 * ((encSetSystem S₀).length + 1) + 1) := by
      have heach : ∀ i ∈ st.2.1, (encNat i).length ≤ (encSetSystem S₀).length + 1 := fun i hi =>
        (hnat_le i).trans ((hmem i hi).trans (hsets_le_L.trans (Nat.le_succ _)))
      have hxs : ∀ xs : List ℕ,
          (∀ i ∈ xs, (encNat i).length ≤ (encSetSystem S₀).length + 1) →
          (encList encNat xs).length ≤ xs.length * (2 * ((encSetSystem S₀).length + 1) + 1) := by
        intro xs hxs
        induction xs with
        | nil => simp [encList_nil]
        | cons a l ih =>
          rw [encList_cons, List.length_append, length_frame, List.length_cons,
            Nat.add_mul, Nat.one_mul]
          have ha := hxs a List.mem_cons_self
          have hl := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
          omega
      exact (hxs st.2.1 heach).trans (Nat.mul_le_mul_right _ (hlen.trans hj))
    have hopt_enc : (encOption encNat st.2.2).length ≤ (encSetSystem S₀).length + 2 := by
      cases ho : st.2.2 with
      | none => simp [encOption_none]
      | some c =>
        rw [encOption_some, List.length_cons]
        have := (hnat_le c).trans ((hopt c ho).trans hsets_le_L)
        omega
    have henc_st : (encSCFindState st).length ≤ 10 * ((encSetSystem S₀).length + 1) ^ 2 + 20 := by
      change (encPair (encPair encSetSystem encNat)
        (encPair (encList encNat) (encOption encNat)) st).length ≤ _
      rw [length_encPair, length_encPair, length_encPair]
      have hst_sys : (encSetSystem st.1.1).length ≤ (encSetSystem S₀).length := by
        change (encPair (encList encNat) encNatSetList (st.1.1.ground, st.1.1.sets)).length ≤
          (encPair (encList encNat) encNatSetList (S₀.ground, S₀.sets)).length
        rw [length_encPair, length_encPair]
        dsimp only
        omega
      have hsq : S₀.sets.length * (2 * ((encSetSystem S₀).length + 1) + 1) ≤
          3 * ((encSetSystem S₀).length + 1) ^ 2 := by
        nlinarith
      have hL_le : (encSetSystem S₀).length ≤ ((encSetSystem S₀).length + 1) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hsubl.length_le, hsets_len, henc_st⟩
  have hcSolve_FT : cSolve.FactorTimePolySpace Ksc := by
    let Ls : SetSystem → ℕ := fun S => (encSetSystem S).length
    let Fb : SetSystem → ℕ := fun S => 10 * (Ls S + 1) ^ 2 + 20
    have hFb : PolyBounded Ls Fb :=
      ((PolyBounded.const 10).mul ((PolyBounded.self.add (.const 1)).pow 2)).add (.const 20)
    have hsets_poly : PolyBounded Ls (fun S => S.sets.length) :=
      PolyBounded.of_forall_le 1 1 fun S => by
        have hs : (encNatSetList S.sets).length ≤ Ls S := by
          simp only [Ls, encSetSystem_apply, encSetSystemFields]
          exact length_le_encPair_right (encList encNat) encNatSetList (S.ground, S.sets)
        have := (length_le_length_encList (encList encNat) S.sets).trans hs
        simp only [Nat.one_mul, pow_one]
        omega
    let Tpoly : SetSystem → ℕ := fun S =>
      cN * (Ls S + 1) ^ dN +
      CI * (Ls S + 1) ^ dI +
      (S.sets.length + 1) * (2 * CS * (Fb S + 1) ^ dS + Fb S +
        (Ls S + 2) ^ 2) +
      cFT * (Fb S + 1) ^ dFT
    have hTpoly : PolyBounded Ls Tpoly :=
      (((PolyBounded.of_forall_le cN dN fun _ => le_rfl).add
        (PolyBounded.of_forall_le CI dI fun _ => le_rfl)).add
        ((hsets_poly.add (.const 1)).mul
          ((((PolyBounded.const (2 * CS)).mul ((hFb.add (.const 1)).pow dS)).add hFb).add
            ((PolyBounded.self.add (.const 2)).pow 2)))).add
        ((PolyBounded.const cFT).mul ((hFb.add (.const 1)).pow dFT))
    let Spoly : SetSystem → ℕ := fun S =>
      cNS * (Ls S + 1) ^ dNS +
      CI * (Ls S + 1) ^ dI +
      CS * (Fb S + 1) ^ dS + Fb S + (Ls S + 1) +
      cFS * (Fb S + 1) ^ dFS
    have hSpoly : PolyBounded Ls Spoly :=
      (((((PolyBounded.of_forall_le cNS dNS fun _ => le_rfl).add
        (PolyBounded.of_forall_le CI dI fun _ => le_rfl)).add
        ((PolyBounded.const CS).mul ((hFb.add (.const 1)).pow dS))).add hFb).add
        (PolyBounded.self.add (.const 1))).add
        ((PolyBounded.const cFS).mul ((hFb.add (.const 1)).pow dFS))
    have hclk : ∀ S : SetSystem, (encNat S.sets.length).length ≤ (encSetSystem S).length + 1 := by
      intro S
      have hs : (encNatSetList S.sets).length ≤ (encSetSystem S).length := by
        simp only [encSetSystem_apply, encSetSystemFields]
        exact length_le_encPair_right (encList encNat) encNatSetList (S.ground, S.sets)
      exact (hnat_le S.sets.length).trans
        (((length_le_length_encList (encList encNat) S.sets).trans hs).trans (Nat.le_succ _))
    have hSpace : PolyBounded (fun S => (encSetSystem S).length) cSolve.space := by
      refine hSpoly.mono fun S => ?_
      have hroundS : NativeCertificate.maxRoundSpace cStep S.sets.length (scFindInit S) ≤
          CS * (Fb S + 1) ^ dS := by
        apply NativeCertificate.maxRoundSpace_le
        intro j hj
        obtain ⟨_, _, henc⟩ := hstate_inv S j hj
        have hs := (hCS (scFindStep^[j] (scFindInit S))).2
        exact hs.trans
          (Nat.mul_le_mul_left CS (Nat.pow_le_pow_left (Nat.add_le_add_right henc 1) dS))
      have hmaxL : NativeCertificate.maxStateLength encSCFindState scFindStep S.sets.length
          (scFindInit S) ≤ Fb S := by
        apply NativeCertificate.maxStateLength_le
        intro j hj
        exact (hstate_inv S j hj).2.2
      have hfinS : (NativeCertificate.ofPolyTime hfinish).space
          (scFindStep^[S.sets.length] (scFindInit S)) ≤ cFS * (Fb S + 1) ^ dFS := by
        have := (hstate_inv S S.sets.length le_rfl).2.2
        exact (hFS _).trans
          (Nat.mul_le_mul_left cFS (Nat.pow_le_pow_left (Nat.add_le_add_right this 1) dFS))
      have hnS := hCNS S
      have hiS := (hCI S).2
      have hclkS := hclk S
      change cLoop.space S + (NativeCertificate.ofPolyTime hfinish).space
        (scFindStep^[S.sets.length] (scFindInit S)) ≤ Spoly S
      simp only [cLoop, NativeCertificate.iterate_space, Spoly, Ls]
      omega
    have ht : ∀ S : SetSystem, cSolve.time S ≤ Ksc S * Tpoly S := fun S => by
      have hroundT : NativeCertificate.maxRoundTime cStep S.sets.length (scFindInit S) ≤
          Ksc S * (2 * CS * (Fb S + 1) ^ dS) := by
        apply NativeCertificate.maxRoundTime_le
        intro j hj
        obtain ⟨hg, hs, henc⟩ := hstate_inv S j hj
        set st := scFindStep^[j] (scFindInit S)
        have ht_step := (hCS st).1
        have hs_tail : st.1.1.sets.tail.length ≤ S.sets.length := by
          rw [List.length_tail]
          exact (Nat.sub_le _ _).trans hs
        have hfuel := hKsc_of_sub (T := ⟨st.1.1.ground, st.1.1.sets.tail⟩) hg hs_tail
        have h1 : CS * (scFuel (scNorm4 ⟨st.1.1.ground, st.1.1.sets.tail⟩) + 1) *
            ((encSCFindState st).length + 1) ^ dS ≤
            CS * (2 * Ksc S) * (Fb S + 1) ^ dS := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left CS hfuel)
            (Nat.pow_le_pow_left (Nat.add_le_add_right henc 1) dS)
        have h2 : CS * (2 * Ksc S) * (Fb S + 1) ^ dS = Ksc S * (2 * CS * (Fb S + 1) ^ dS) := by
          ring
        exact ht_step.trans (h1.trans_eq h2)
      have hmaxL : NativeCertificate.maxStateLength encSCFindState scFindStep S.sets.length
          (scFindInit S) ≤ Fb S := by
        apply NativeCertificate.maxStateLength_le
        intro j hj
        exact (hstate_inv S j hj).2.2
      have hfinT : (NativeCertificate.ofPolyTime hfinish).time
          (scFindStep^[S.sets.length] (scFindInit S)) ≤ cFT * (Fb S + 1) ^ dFT := by
        have := (hstate_inv S S.sets.length le_rfl).2.2
        exact (hFT _).trans
          (Nat.mul_le_mul_left cFT (Nat.pow_le_pow_left (Nat.add_le_add_right this 1) dFT))
      have hK1 := hKsc_ge1 S
      have hnT : (NativeCertificate.ofPolyTime hCount).time S ≤
          Ksc S * (cN * ((encSetSystem S).length + 1) ^ dN) := by
        exact (hCN S).trans (Nat.le_mul_of_pos_left _ hK1)
      have hiT : cInit.time S ≤ Ksc S * (CI * ((encSetSystem S).length + 1) ^ dI) := by
        have := (hCI S).1
        rwa [mul_comm CI (Ksc S), mul_assoc] at this
      have hclkS : ((encNat S.sets.length).length + 1) ^ 2 ≤
          ((encSetSystem S).length + 2) ^ 2 :=
        Nat.pow_le_pow_left (by have := hclk S; omega) 2
      have hmaxL_k : NativeCertificate.maxStateLength encSCFindState scFindStep S.sets.length
          (scFindInit S) ≤ Ksc S * Fb S :=
        hmaxL.trans (Nat.le_mul_of_pos_left _ hK1)
      have hclk_k : ((encNat S.sets.length).length + 1) ^ 2 ≤
          Ksc S * ((encSetSystem S).length + 2) ^ 2 :=
        hclkS.trans (Nat.le_mul_of_pos_left _ hK1)
      have hfin_k : (NativeCertificate.ofPolyTime hfinish).time
          (scFindStep^[S.sets.length] (scFindInit S)) ≤ Ksc S * (cFT * (Fb S + 1) ^ dFT) :=
        hfinT.trans (Nat.le_mul_of_pos_left _ hK1)
      change cLoop.time S + (NativeCertificate.ofPolyTime hfinish).time
        (scFindStep^[S.sets.length] (scFindInit S)) ≤ Ksc S * Tpoly S
      simp only [cLoop, NativeCertificate.iterate_time, Tpoly, Ls]
      have hbody :
          (S.sets.length + 1) *
            (NativeCertificate.maxRoundTime cStep S.sets.length (scFindInit S) +
              NativeCertificate.maxStateLength encSCFindState scFindStep S.sets.length
                (scFindInit S) +
              ((encNat S.sets.length).length + 1) ^ 2) ≤
          Ksc S * ((S.sets.length + 1) * (2 * CS * (Fb S + 1) ^ dS + Fb S +
            ((encSetSystem S).length + 2) ^ 2)) := by
        calc (S.sets.length + 1) *
              (NativeCertificate.maxRoundTime cStep S.sets.length (scFindInit S) +
                NativeCertificate.maxStateLength encSCFindState scFindStep S.sets.length
                  (scFindInit S) +
                ((encNat S.sets.length).length + 1) ^ 2)
            ≤ (S.sets.length + 1) * (Ksc S * (2 * CS * (Fb S + 1) ^ dS) + Ksc S * Fb S +
                Ksc S * ((encSetSystem S).length + 2) ^ 2) := by
              apply Nat.mul_le_mul_left
              exact Nat.add_le_add (Nat.add_le_add hroundT hmaxL_k) hclk_k
          _ = Ksc S * ((S.sets.length + 1) * (2 * CS * (Fb S + 1) ^ dS + Fb S +
                ((encSetSystem S).length + 2) ^ 2)) := by ring
      calc (NativeCertificate.ofPolyTime hCount).time S + cInit.time S +
            (S.sets.length + 1) *
              (NativeCertificate.maxRoundTime cStep S.sets.length (scFindInit S) +
                NativeCertificate.maxStateLength encSCFindState scFindStep S.sets.length
                  (scFindInit S) +
                ((encNat S.sets.length).length + 1) ^ 2) +
            (NativeCertificate.ofPolyTime hfinish).time
              (scFindStep^[S.sets.length] (scFindInit S))
          ≤ Ksc S * (cN * ((encSetSystem S).length + 1) ^ dN) +
              Ksc S * (CI * ((encSetSystem S).length + 1) ^ dI) +
              Ksc S * ((S.sets.length + 1) * (2 * CS * (Fb S + 1) ^ dS + Fb S +
                ((encSetSystem S).length + 2) ^ 2)) +
              Ksc S * (cFT * (Fb S + 1) ^ dFT) := by
            exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnT hiT) hbody) hfin_k
        _ = Ksc S * (cN * ((encSetSystem S).length + 1) ^ dN +
              CI * ((encSetSystem S).length + 1) ^ dI +
              (S.sets.length + 1) * (2 * CS * (Fb S + 1) ^ dS + Fb S +
                ((encSetSystem S).length + 2) ^ 2) +
              cFT * (Fb S + 1) ^ dFT) := by ring
    exact NativeCertificate.FactorTimePolySpace.of_polyBounded hTpoly hSpace ht
  exact ⟨cSolve, hcSolve_FT⟩

/-- Real bound `scFactorBound S ≤ 9 * scBase ^ (60 * |U| + 90 * |𝒞|)`. -/
theorem scFactorBound_le_scBase (S : SetSystem) :
    (scFactorBound S : ℝ) ≤ 9 * scBase ^ (60 * S.ground.length + 90 * S.sets.length) := by
  set M := 60 * S.ground.length + 90 * S.sets.length
  have hdiv_le : ((394 ^ M / 393 ^ M : ℕ) : ℝ) ≤ scBase ^ M := by
    have hmul : (394 ^ M / 393 ^ M) * 393 ^ M ≤ 394 ^ M := Nat.div_mul_le_self _ _
    have hmulR : ((394 ^ M / 393 ^ M : ℕ) : ℝ) * ((393 ^ M : ℕ) : ℝ) ≤ ((394 ^ M : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hpos : (0 : ℝ) < ((393 ^ M : ℕ) : ℝ) := by positivity
    have hdiv' : ((394 ^ M / 393 ^ M : ℕ) : ℝ) ≤
        ((394 ^ M : ℕ) : ℝ) / ((393 ^ M : ℕ) : ℝ) := (le_div_iff₀ hpos).mpr hmulR
    have hb : scBase ^ M = ((394 ^ M : ℕ) : ℝ) / ((393 ^ M : ℕ) : ℝ) := by
      rw [scBase_eq_rat]; rw [div_pow]; push_cast; rfl
    exact hdiv'.trans_eq hb.symm
  have h1 : (1 : ℝ) ≤ scBase ^ M := one_le_pow₀ scBase_gt_one.le
  change ((4 * (394 ^ M / 393 ^ M + 1) + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

/-- **Theorem `rooij` (van Rooij–Bodlaender, search/Min Set-Cover version)**: Given any bounded-4
`SetSystem` `S`, `scMinCover S` constructs a minimum set cover index list (or certifies that `S` is
uncoverable) in time `O((129/100) ^ (0.6 |U| + 0.9 |C|) * (|enc| + 1) ^ e)` and polynomial space on
a multi-tape Turing machine. -/
theorem theorem_rooij_search :
    ∃ (solve : SetSystem → Option (List ℕ)) (e c : ℕ) (t s : SetSystem → ℕ),
      ComputableInO solve encSetSystem (encOption (encList encNat)) t s ∧
      (∀ S : SetSystem, (t S : ℝ) ≤
        c * ((129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * S.ground.length +
          (9 / 10 : ℝ) * S.sets.length) * ((encSetSystem S).length + 1) ^ e) + c) ∧
      (∀ S : SetSystem, s S ≤ c * ((encSetSystem S).length + 1) ^ e + c) ∧
      (∀ S : SetSystem, (∀ A ∈ S.sets, A.length ≤ 4) →
        match solve S with
        | none => ¬ S.Coverable
        | some I => S.Coverable ∧ S.isCoverList I = true ∧ I.Nodup ∧
            I.length = S.optCoverSize) := by
  obtain ⟨cSolve, hcSolve_FT⟩ := exists_scMinCover_factorTime
  obtain ⟨e, hcomp⟩ := hcSolve_FT.computableInO
  refine ⟨scMinCover, e, 9,
    fun S => scFactorBound S * ((encSetSystem S).length + 1) ^ e,
    fun S => ((encSetSystem S).length + 1) ^ e,
    hcomp, fun S => ?_, fun S => ?_, fun S h4 => scMinCover_spec S h4⟩
  · have h5 : ((394 / 393 : ℝ) ^ 5) ≤ (101279 / 100000 : ℝ) := by norm_num
    have h25 : ((394 / 393 : ℝ) ^ 25) ≤ (106561 / 100000 : ℝ) := by
      calc (394 / 393 : ℝ) ^ 25 = ((394 / 393 : ℝ) ^ 5) ^ 5 := by norm_num
        _ ≤ (101279 / 100000 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h5 5
        _ ≤ 106561 / 100000 := by norm_num
    have h100 : scBase ^ 100 ≤ (129 / 100 : ℝ) := by
      rw [scBase_eq_rat]
      calc (394 / 393 : ℝ) ^ 100 = ((394 / 393 : ℝ) ^ 25) ^ 4 := by norm_num
        _ ≤ (106561 / 100000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h25 4
        _ ≤ 129 / 100 := by norm_num
    set M := 60 * S.ground.length + 90 * S.sets.length
    have hKscR := scFactorBound_le_scBase S
    have hbaseR : scBase ^ M ≤ (129 / 100 : ℝ) ^
        ((3 / 5 : ℝ) * S.ground.length + (9 / 10 : ℝ) * S.sets.length) := by
      have hsc_pos : (0 : ℝ) < scBase := by rw [scBase_eq_rat]; norm_num
      have hsplit : scBase ^ M = (scBase ^ (100 : ℝ)) ^ ((M : ℝ) / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsc_pos.le]
        congr 1; ring
      have h2 : scBase ^ (100 : ℝ) ≤ (129 / 100 : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h100
      have hexp : (M : ℝ) / 100 = (3 / 5 : ℝ) * S.ground.length + (9 / 10 : ℝ) * S.sets.length := by
        simp only [M]; push_cast; ring
      rw [hsplit, hexp]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hsc_pos.le _) h2 (by positivity)
    have hKsc_final : (scFactorBound S : ℝ) ≤ 9 * (129 / 100 : ℝ) ^
        ((3 / 5 : ℝ) * S.ground.length + (9 / 10 : ℝ) * S.sets.length) :=
      hKscR.trans (by linarith)
    have hpoly_nn : (0 : ℝ) ≤ (((encSetSystem S).length + 1 : ℕ) : ℝ) ^ e := by positivity
    have hmul := mul_le_mul_of_nonneg_right hKsc_final hpoly_nn
    push_cast at hmul ⊢
    linarith [show (0 : ℝ) ≤ 9 by norm_num]
  · nlinarith [Nat.one_le_pow e ((encSetSystem S).length + 1) (by omega)]

end Papers.arxiv_1503_02920
