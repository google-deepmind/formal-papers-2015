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

public import Papers.arxiv_1512_03547.Twins
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_1512_03547.Binomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Section 2.6: Hypergraphs

Propositions `prop:random-hyp`, `prop:weak-is-strong`, `prop:skeleton`, `prop:proportion`, and
Lemma `lem:skeleton-defect` (`main.tex:1762–1952`) of Babai,
*Graph Isomorphism in Quasipolynomial Time*.

A hypergraph on `V` is a finite family `H : Finset (Finset V)` of edges; its automorphism group
`hypAut H` consists of the permutations `σ` with `E^σ ∈ H ↔ E ∈ H`.

## Main declarations

- `hypSupport`, `prop_random_hyp`: Proposition `prop:random-hyp` (in a uniform random `d`-uniform
  hypergraph with `n` vertices and `m` edges, the fraction with support `< m * d` is
  `≤ m (m - 1) d² / n < (m d)² / n`).
- `prop_weak_is_strong`: Proposition `prop:weak-is-strong` (in a hypergraph, weak twins are strong
  twins).
- `hypSkeleton`, `IsNontrivialUniform`, `prop_skeleton`: Proposition `prop:skeleton` (every
  nontrivial `d`-uniform hypergraph with `d ≤ n / 2` has a nontrivial `t`-skeleton for some
  `t ≤ min(d, 1 + log₂ m)`).
- `prop_proportion`: Proposition `prop:proportion` (in a nonempty regular `d`-uniform hypergraph,
  for every `S ⊆ V` some edge `E` has `|E ∩ S| ≥ α d`, where `α = |S| / |V|`).
- `lem_skeleton_defect`: Lemma `lem:skeleton-defect` (Skeleton Defect Lemma: for a nontrivial
  regular `d`-uniform hypergraph with `d ≤ n / 2` and `(7/4) log₂ m ≤ t ≤ (3/4) d`, the
  `t`-skeleton has relative symmetry defect `> 1/4`).
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

variable {V : Type*} [DecidableEq V]

/-- The automorphism group of the hypergraph `(V, H)`. -/
def hypAut (H : Finset (Finset V)) : Subgroup (Perm V) where
  carrier := {σ | ∀ E : Finset V, E.image σ ∈ H ↔ E ∈ H}
  one_mem' _ := by simp
  mul_mem' {σ τ} hσ hτ E := by
    simp only [Set.mem_ofPred_eq] at hσ hτ
    rw [Perm.coe_mul, ← image_image, hσ, hτ]
  inv_mem' {σ} hσ E := by
    simp only [Set.mem_ofPred_eq] at hσ
    rw [← hσ, image_image, ← Perm.coe_mul, mul_inv_cancel, Perm.coe_one, image_id]

theorem mem_hypAut {H : Finset (Finset V)} {σ : Perm V} :
    σ ∈ hypAut H ↔ ∀ E : Finset V, E.image σ ∈ H ↔ E ∈ H := Iff.rfl

omit [DecidableEq V] in
/-- A transposition preserves `E` when it swaps two members or two non-members of `E`. -/
theorem swap_apply_mem_of_iff [DecidableEq V] {a b u : V} {E : Finset V} (h : a ∈ E ↔ b ∈ E)
    (hu : u ∈ E) : swap a b u ∈ E := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · exact h.mp (h1 ▸ hu)
  · exact h.mpr (h2 ▸ hu)
  · exact hu

theorem image_swap_of_iff {a b : V} {E : Finset V} (h : a ∈ E ↔ b ∈ E) :
    E.image (swap a b) = E := by
  ext w
  simp only [mem_image]
  refine ⟨fun ⟨u, hu, hw⟩ ↦ hw ▸ swap_apply_mem_of_iff h hu, fun hw ↦ ⟨swap a b w,
    swap_apply_mem_of_iff h hw, swap_apply_self _ _ _⟩⟩

/-- `E ↦ E^g` agrees with `E ↦ E^{h₁}` when `g = h₁ h₂` and `h₂` preserves `E`. -/
theorem image_mul_of_image_eq {g h₁ h₂ : Perm V} {E : Finset V} (hg : g = h₁ * h₂)
    (h₂E : E.image h₂ = E) : E.image g = E.image h₁ := by
  rw [hg, Perm.coe_mul, ← image_image, h₂E]

/-- **Proposition `prop:weak-is-strong`.** In a hypergraph, weak twins are strong twins. -/
theorem prop_weak_is_strong {H : Finset (Finset V)} {x y : V} (h : WeakTwins (hypAut H) x y) :
    StrongTwins (hypAut H) x y := by
  obtain ⟨hxy, hs | ⟨z, hzx, hzy, hz⟩⟩ := weakTwins_iff.mp h
  · exact strongTwins_iff.mpr ⟨hxy, hs⟩
  refine strongTwins_iff.mpr ⟨hxy, ?_⟩
  have hzi := (hypAut H).inv_mem hz
  rw [cyc3_inv hxy hzx.symm hzy.symm] at hzi
  -- `(x y z) = (x y)(y z)` and `(x y z)⁻¹ = (y x z) = (x y)(x z)`
  have e1 : cyc3 x y z = swap x y * swap y z := cyc3_def x y z
  have e2 : cyc3 y x z = swap x y * swap x z := by rw [cyc3_def, swap_comm y x]
  have key : ∀ E : Finset V, ∃ g ∈ hypAut H, E.image g = E.image (swap x y) := by
    intro E
    have one : (x ∈ E ↔ y ∈ E) → ∃ g ∈ hypAut H, E.image g = E.image (swap x y) := fun h ↦
      ⟨1, (hypAut H).one_mem, by rw [Perm.coe_one, image_id, image_swap_of_iff h]⟩
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · exact one (iff_of_true hxE hyE)
    · by_cases hzE : z ∈ E
      · exact ⟨_, hzi, image_mul_of_image_eq e2 (image_swap_of_iff (iff_of_true hxE hzE))⟩
      · exact ⟨_, hz, image_mul_of_image_eq e1 (image_swap_of_iff (iff_of_false hyE hzE))⟩
    · by_cases hzE : z ∈ E
      · exact ⟨_, hz, image_mul_of_image_eq e1 (image_swap_of_iff (iff_of_true hyE hzE))⟩
      · exact ⟨_, hzi, image_mul_of_image_eq e2 (image_swap_of_iff (iff_of_false hxE hzE))⟩
    · exact one (iff_of_false hxE hyE)
  intro E
  constructor
  · intro hE
    obtain ⟨g, hg, hgE⟩ := key (E.image (swap x y))
    have hss : (E.image (swap x y)).image (swap x y) = E := by
      rw [image_image]
      convert image_id (s := E)
      funext w
      simp
    rw [hss] at hgE
    rw [← hgE]
    exact (hg _).mpr hE
  · intro hE
    obtain ⟨g, hg, hgE⟩ := key E
    rw [← hgE]
    exact (hg E).mpr hE

/-- **Proposition `prop:proportion`.** Let `H` be a nonempty, regular, `d`-uniform hypergraph on
a nonempty finite set `V` and `S ⊆ V`, `α = |S| / |V|`. Then some edge `E` satisfies
`|E ∩ S| ≥ α d`. -/
theorem prop_proportion [Fintype V] [Nonempty V] {H : Finset (Finset V)} (hne : H.Nonempty)
    {d r : ℕ} (hunif : ∀ E ∈ H, #E = d) (hreg : ∀ x, #{E ∈ H | x ∈ E} = r) (S : Finset V) :
    ∃ E ∈ H, (#S / Fintype.card V : ℝ) * d ≤ #(E ∩ S) := by
  have h1 : ∑ E ∈ H, #(S ∩ E) = #S * r := sum_card_inter fun a _ ↦ hreg a
  have h2 : ∑ E ∈ H, #E = Fintype.card V * r := sum_card hreg
  have h3 : ∑ E ∈ H, #E = #H * d := by rw [sum_congr rfl hunif]; simp
  by_contra! hc
  obtain ⟨E₀, hE₀⟩ := hne
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ∀ E ∈ H, (#(S ∩ E) : ℝ) * n < #S * d := fun E hE ↦ by
    have := hc E hE
    rw [inter_comm]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hn] at this
    exact this
  have hsum := sum_lt_sum_of_nonempty ⟨E₀, hE₀⟩ hlt
  rw [← sum_mul, sum_const, nsmul_eq_mul] at hsum
  have h1' : (∑ E ∈ H, (#(S ∩ E) : ℝ)) = #S * r := by exact_mod_cast h1
  have h23 : (#H : ℝ) * d = n * r := by
    have := h2.symm.trans h3
    simp only [n]
    exact_mod_cast this.symm
  rw [h1'] at hsum
  have : (#H : ℝ) * (#S * d) = #S * r * n := by linear_combination (#S : ℝ) * h23
  linarith

/-! ### Random hypergraphs (`prop:random-hyp`) -/

/-- The support `U(X) = ⋃_{E ∈ X} E` of a hypergraph `X`. -/
def hypSupport (X : Finset (Finset V)) : Finset V := X.biUnion id

/-- Sum of `|E ∩ W|` over all `d`-subsets `E` of `V` equals `|W| * C(n - 1, d - 1)`. -/
private lemma sum_powersetCard_card_inter [Fintype V] (d : ℕ) (hd : 1 ≤ d) (W : Finset V) :
    ∑ E ∈ (univ : Finset V).powersetCard d, #(E ∩ W) =
      #W * (Fintype.card V - 1).choose (d - 1) := by
  have h1 : ∑ E ∈ (univ : Finset V).powersetCard d, #(E ∩ W) =
      ∑ v ∈ W, #{E ∈ (univ : Finset V).powersetCard d | v ∈ E} := by
    calc ∑ E ∈ (univ : Finset V).powersetCard d, #(E ∩ W)
        = ∑ E ∈ (univ : Finset V).powersetCard d, ∑ v ∈ W, if v ∈ E then 1 else 0 := by
            refine sum_congr rfl fun E _ ↦ ?_
            rw [card_eq_sum_ones, ← sum_filter]
            congr 1
            ext v
            simp [and_comm]
      _ = ∑ v ∈ W, ∑ E ∈ (univ : Finset V).powersetCard d, if v ∈ E then 1 else 0 := sum_comm
      _ = ∑ v ∈ W, #{E ∈ (univ : Finset V).powersetCard d | v ∈ E} := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [card_filter]
  rw [h1]
  have hconst : ∀ v ∈ W, #{E ∈ (univ : Finset V).powersetCard d | v ∈ E} =
      (Fintype.card V - 1).choose (d - 1) := by
    intro v _
    have hbij : #{E ∈ (univ : Finset V).powersetCard d | v ∈ E} =
        #((univ.erase v).powersetCard (d - 1)) := by
      refine card_bij (fun E _ ↦ E.erase v) ?_ ?_ ?_
      · intro E hE
        simp only [mem_filter, mem_powersetCard] at hE
        rcases hE with ⟨⟨-, hEd⟩, hvE⟩
        rw [mem_powersetCard]
        refine ⟨subset_iff.mpr fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).left, mem_univ x⟩, ?_⟩
        rw [card_erase_of_mem hvE, hEd]
      · intro E₁ hE₁ E₂ hE₂ heq
        have hv₁ : v ∈ E₁ := (mem_filter.mp hE₁).right
        have hv₂ : v ∈ E₂ := (mem_filter.mp hE₂).right
        rw [← insert_erase hv₁, ← insert_erase hv₂, heq]
      · intro F hF
        rw [mem_powersetCard] at hF
        rcases hF with ⟨hFsub, hFcard⟩
        have hvF : v ∉ F := fun hv ↦ (mem_erase.mp (hFsub hv)).left rfl
        refine ⟨insert v F, ?_, erase_insert hvF⟩
        simp only [mem_filter, mem_powersetCard]
        exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hvF, hFcard]; omega⟩,
          mem_insert_self v F⟩
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ]
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]

/-- **Proposition `prop:random-hyp`.** For a uniform random `d`-uniform hypergraph `X` on `V`
(`|V| = n`) with `m` edges, the number of hypergraphs with support size `< m * d` satisfies
`n * #{X | |U(X)| < m * d} ≤ m * (m - 1) * d² * #Ω_H` (and in particular `< (m * d)² * #Ω_H`
when `m ≥ 1`, `d ≥ 1`, and `Ω_H` is nonempty). -/
theorem prop_random_hyp [Fintype V] {d m : ℕ} (hd : 1 ≤ d) (hdm : m ≤ (Fintype.card V).choose d) :
    Fintype.card V *
        #{X ∈ ((univ : Finset V).powersetCard d).powersetCard m | #(hypSupport X) < m * d} ≤
      m * (m - 1) * d ^ 2 * #(((univ : Finset V).powersetCard d).powersetCard m) := by
  set n := Fintype.card V
  set Eset := (univ : Finset V).powersetCard d
  set ΩH := Eset.powersetCard m
  have hEcard : #Eset = n.choose d := by simp [Eset, card_powersetCard, n]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp [ΩH]
  set ΩH' := Eset.powersetCard (m - 1)
  -- Pointwise bound: `m * d - |U(X)| ≤ ∑_{E ∈ X} |E ∩ U(X \ {E})|`.
  have hpt : ∀ X ∈ ΩH, m * d - #(hypSupport X) ≤
      ∑ E ∈ X, #(E ∩ hypSupport (X.erase E)) := by
    intro X hX
    rcases mem_powersetCard.mp hX with ⟨hXsub, hXcard⟩
    have hunif : ∀ E ∈ X, #E = d := fun E hE ↦ (mem_powersetCard.mp (hXsub hE)).right
    have hdisj : Set.Pairwise (X : Set (Finset V))
        (fun E₁ E₂ ↦ Disjoint (E₁ \ hypSupport (X.erase E₁)) (E₂ \ hypSupport (X.erase E₂))) := by
      intro E₁ hE₁ E₂ hE₂ hne
      rw [disjoint_left]
      intro v hv₁ hv₂
      have hvE₂ : v ∈ E₂ := (mem_sdiff.mp hv₂).left
      have hvNot : v ∉ hypSupport (X.erase E₁) := (mem_sdiff.mp hv₁).right
      apply hvNot
      exact mem_biUnion.mpr ⟨E₂, mem_erase.mpr ⟨hne.symm, hE₂⟩, hvE₂⟩
    have hsubU : X.biUnion (fun E ↦ E \ hypSupport (X.erase E)) ⊆ hypSupport X := by
      intro v hv
      rcases mem_biUnion.mp hv with ⟨E, hE, hvE⟩
      exact mem_biUnion.mpr ⟨E, hE, (mem_sdiff.mp hvE).left⟩
    have hsumU : ∑ E ∈ X, #(E \ hypSupport (X.erase E)) ≤ #(hypSupport X) := by
      rw [← card_biUnion hdisj]
      exact card_le_card hsubU
    have hsum_add : ∑ E ∈ X, #(E \ hypSupport (X.erase E)) +
        ∑ E ∈ X, #(E ∩ hypSupport (X.erase E)) = m * d := by
      rw [← sum_add_distrib]
      calc ∑ E ∈ X, (#(E \ hypSupport (X.erase E)) + #(E ∩ hypSupport (X.erase E)))
          = ∑ E ∈ X, #E := sum_congr rfl fun E _ ↦ card_sdiff_add_card_inter _ _
        _ = ∑ _E ∈ X, d := sum_congr rfl hunif
        _ = m * d := by rw [sum_const, hXcard, smul_eq_mul]
    omega
  -- Markov step: `#{X ∈ ΩH | |U(X)| < m * d} ≤ ∑_{X ∈ ΩH} (m * d - |U(X)|)`.
  have hmarkov : #{X ∈ ΩH | #(hypSupport X) < m * d} ≤ ∑ X ∈ ΩH, (m * d - #(hypSupport X)) := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun X _ ↦ ?_
    split_ifs with hlt <;> omega
  -- Double counting pairs `(X, E)` with `E ∈ X` as `(X', E)` with `X' ∈ ΩH'` and `E ∈ Eset \ X'`.
  have hswap : ∑ X ∈ ΩH, ∑ E ∈ X, #(E ∩ hypSupport (X.erase E)) =
      ∑ X' ∈ ΩH', ∑ E ∈ Eset \ X', #(E ∩ hypSupport X') := by
    let S₁ := ΩH.sigma fun X ↦ X
    let S₂ := ΩH'.sigma fun X' ↦ Eset \ X'
    rw [← sum_sigma ΩH (fun X ↦ X) (fun p ↦ #(p.2 ∩ hypSupport (p.1.erase p.2))),
      ← sum_sigma ΩH' (fun X' ↦ Eset \ X') (fun p ↦ #(p.2 ∩ hypSupport p.1))]
    refine sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_sigma.mp hp with ⟨hX, hEX⟩
      rcases mem_powersetCard.mp hX with ⟨hXsub, hXcard⟩
      refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset p.2 p.1).trans hXsub, ?_⟩,
        mem_sdiff.mpr ⟨hXsub hEX, notMem_erase p.2 p.1⟩⟩
      rw [card_erase_of_mem hEX, hXcard]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hE : p₁.2 = p₂.2 := congrArg Sigma.snd heq
      have hX : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst heq
      have h1 : p₁.2 ∈ p₁.1 := (mem_sigma.mp hp₁).right
      have h2 : p₂.2 ∈ p₂.1 := (mem_sigma.mp hp₂).right
      have hXeq : p₁.1 = p₂.1 := by rw [← insert_erase h1, ← insert_erase h2, hX, hE]
      cases p₁; cases p₂; simp_all
    · intro q hq
      rcases mem_sigma.mp hq with ⟨hX', hE⟩
      rcases mem_powersetCard.mp hX' with ⟨hX'sub, hX'card⟩
      rcases mem_sdiff.mp hE with ⟨hEEset, hEnX'⟩
      refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
      · refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hEEset hX'sub, ?_⟩,
          mem_insert_self q.2 q.1⟩
        rw [card_insert_of_notMem hEnX', hX'card]
        omega
      · ext
        · simp [erase_insert hEnX']
        · rfl
    · intro _ _; rfl
  -- Bound the inner sum for each `X' ∈ ΩH'`.
  have hinner : ∀ X' ∈ ΩH',
      n * #Eset * (∑ E ∈ Eset \ X', #(E ∩ hypSupport X')) ≤
        (m - 1) * d ^ 2 * #Eset * (#Eset - (m - 1)) := by
    intro X' hX'
    rcases mem_powersetCard.mp hX' with ⟨hX'sub, hX'card⟩
    set W := hypSupport X'
    have hWle : #W ≤ (m - 1) * d := by
      calc #W = #(X'.biUnion id) := rfl
        _ ≤ ∑ E ∈ X', #E := card_biUnion_le
        _ = ∑ _E ∈ X', d := sum_congr rfl fun E hE ↦ (mem_powersetCard.mp (hX'sub hE)).right
        _ = (m - 1) * d := by rw [sum_const, hX'card, smul_eq_mul]
    have hsumAll : ∑ E ∈ Eset, #(E ∩ W) = #W * (n - 1).choose (d - 1) :=
      sum_powersetCard_card_inter d hd W
    have hsumX' : ∑ E ∈ X', #(E ∩ W) = (m - 1) * d := by
      calc ∑ E ∈ X', #(E ∩ W)
          = ∑ E ∈ X', #E := sum_congr rfl fun E hE ↦ by
              have hEW : E ⊆ W := subset_biUnion_of_mem id hE
              rw [inter_eq_left.mpr hEW]
        _ = ∑ _E ∈ X', d := sum_congr rfl fun E hE ↦ (mem_powersetCard.mp (hX'sub hE)).right
        _ = (m - 1) * d := by rw [sum_const, hX'card, smul_eq_mul]
    have hsplit : ∑ E ∈ Eset \ X', #(E ∩ W) + (m - 1) * d = ∑ E ∈ Eset, #(E ∩ W) := by
      have hsd := sum_sdiff (f := fun E ↦ #(E ∩ W)) hX'sub
      omega
    have hSle : ∑ E ∈ Eset, #(E ∩ W) ≤ #Eset * d := by
      calc ∑ E ∈ Eset, #(E ∩ W)
          ≤ ∑ E ∈ Eset, #E := sum_le_sum fun E _ ↦ card_le_card inter_subset_left
        _ = ∑ _E ∈ Eset, d := sum_congr rfl fun E hE ↦ (mem_powersetCard.mp hE).right
        _ = #Eset * d := by rw [sum_const, smul_eq_mul]
    -- Average on `Eset \ X'` is at most average on `Eset`.
    have havg : #Eset * (∑ E ∈ Eset \ X', #(E ∩ W)) ≤
        (#Eset - (m - 1)) * (∑ E ∈ Eset, #(E ∩ W)) := by
      have hmle : m - 1 ≤ #Eset := by omega
      have h1 : #Eset * (∑ E ∈ Eset \ X', #(E ∩ W)) + #Eset * ((m - 1) * d) =
          #Eset * (∑ E ∈ Eset, #(E ∩ W)) := by
        rw [← mul_add, hsplit]
      have h2 : (#Eset - (m - 1)) * (∑ E ∈ Eset, #(E ∩ W)) + (m - 1) * (∑ E ∈ Eset, #(E ∩ W)) =
          #Eset * (∑ E ∈ Eset, #(E ∩ W)) := by
        rw [← add_mul, Nat.sub_add_cancel hmle]
      have h3 : (m - 1) * (∑ E ∈ Eset, #(E ∩ W)) ≤ #Eset * ((m - 1) * d) := by
        calc (m - 1) * (∑ E ∈ Eset, #(E ∩ W))
            ≤ (m - 1) * (#Eset * d) := Nat.mul_le_mul_left _ hSle
          _ = #Eset * ((m - 1) * d) := by ring
      omega
    have hchoose : n * (n - 1).choose (d - 1) = d * n.choose d := by
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · have h0 : Nat.choose 0 d = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [hn0, h0, zero_mul, mul_zero]
      · have h := Nat.add_one_mul_choose_eq (n - 1) (d - 1)
        rw [Nat.sub_add_cancel hnpos, Nat.sub_add_cancel hd] at h
        linarith
    calc n * #Eset * (∑ E ∈ Eset \ X', #(E ∩ W))
        = n * (#Eset * (∑ E ∈ Eset \ X', #(E ∩ W))) := by ring
      _ ≤ n * ((#Eset - (m - 1)) * (∑ E ∈ Eset, #(E ∩ W))) := Nat.mul_le_mul_left _ havg
      _ = (#Eset - (m - 1)) * (#W * (n * (n - 1).choose (d - 1))) := by rw [hsumAll]; ring
      _ = (#Eset - (m - 1)) * (#W * (d * #Eset)) := by rw [hchoose, hEcard]
      _ ≤ (#Eset - (m - 1)) * (((m - 1) * d) * (d * #Eset)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hWle)
      _ = (m - 1) * d ^ 2 * #Eset * (#Eset - (m - 1)) := by ring
  -- Combine via `#ΩH' * (#Eset - (m - 1)) = m * #ΩH`.
  have hrel : #ΩH' * (#Eset - (m - 1)) = m * #ΩH := by
    have h1 : #ΩH' = (#Eset).choose (m - 1) := card_powersetCard _ _
    have h2 : #ΩH = (#Eset).choose m := card_powersetCard _ _
    have h := Nat.choose_succ_right_eq #Eset (m - 1)
    rw [Nat.sub_add_cancel hmpos] at h
    rw [h1, h2, mul_comm m, ← h]
  rcases Nat.eq_zero_or_pos #Eset with hE0 | hEpos
  · have hΩ0 : #ΩH = 0 := by
      rw [card_powersetCard, hE0]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hflt0 : #{X ∈ ΩH | #(hypSupport X) < m * d} = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans hΩ0.le)
    simp [hflt0, hΩ0]
  refine Nat.le_of_mul_le_mul_right ?_ hEpos
  calc n * #{X ∈ ΩH | #(hypSupport X) < m * d} * #Eset
      = n * #Eset * #{X ∈ ΩH | #(hypSupport X) < m * d} := by ring
    _ ≤ n * #Eset * (∑ X ∈ ΩH, (m * d - #(hypSupport X))) := Nat.mul_le_mul_left _ hmarkov
    _ ≤ n * #Eset * (∑ X ∈ ΩH, ∑ E ∈ X, #(E ∩ hypSupport (X.erase E))) :=
          Nat.mul_le_mul_left _ (sum_le_sum hpt)
    _ = ∑ X' ∈ ΩH', n * #Eset * (∑ E ∈ Eset \ X', #(E ∩ hypSupport X')) := by
          rw [hswap, mul_sum]
    _ ≤ ∑ _X' ∈ ΩH', (m - 1) * d ^ 2 * #Eset * (#Eset - (m - 1)) := sum_le_sum hinner
    _ = #ΩH' * (#Eset - (m - 1)) * ((m - 1) * d ^ 2 * #Eset) := by rw [sum_const, smul_eq_mul]; ring
    _ = m * #ΩH * ((m - 1) * d ^ 2 * #Eset) := by rw [hrel]
    _ = m * (m - 1) * d ^ 2 * #ΩH * #Eset := by ring

/-! ### Skeletons (`prop:skeleton`, `lem:skeleton-defect`) -/

/-- **Definition `def:hyp-skeleton`.** The `t`-skeleton `H^(t)` of a hypergraph `H` consists of
all `t`-subsets of `V` contained in at least one edge of `H`. -/
def hypSkeleton [Fintype V] (H : Finset (Finset V)) (t : ℕ) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard t).filter fun F ↦ ∃ E ∈ H, F ⊆ E

/-- A `d`-uniform hypergraph is *nontrivial* if it is neither empty nor complete (`binom(V, d)`). -/
def IsNontrivialUniform [Fintype V] (H : Finset (Finset V)) (d : ℕ) : Prop :=
  H.Nonempty ∧ H ≠ (univ : Finset V).powersetCard d

theorem mem_hypSkeleton [Fintype V] {H : Finset (Finset V)} {t : ℕ} {F : Finset V} :
    F ∈ hypSkeleton H t ↔ #F = t ∧ ∃ E ∈ H, F ⊆ E := by
  simp [hypSkeleton, mem_powersetCard]

private lemma card_hypSkeleton_le [Fintype V] {H : Finset (Finset V)} {d t : ℕ}
    (hunif : ∀ E ∈ H, #E = d) :
    #(hypSkeleton H t) ≤ #H * d.choose t := by
  have hsub : hypSkeleton H t ⊆ H.biUnion fun E ↦ E.powersetCard t := by
    intro F hF
    rcases mem_hypSkeleton.mp hF with ⟨hFt, E, hEH, hFE⟩
    exact mem_biUnion.mpr ⟨E, hEH, mem_powersetCard.mpr ⟨hFE, hFt⟩⟩
  calc #(hypSkeleton H t)
      ≤ #(H.biUnion fun E ↦ E.powersetCard t) := card_le_card hsub
    _ ≤ ∑ E ∈ H, #(E.powersetCard t) := card_biUnion_le
    _ = ∑ _E ∈ H, d.choose t := sum_congr rfl fun E hE ↦ by rw [card_powersetCard, hunif E hE]
    _ = #H * d.choose t := by rw [sum_const, smul_eq_mul]

/-- **Proposition `prop:skeleton`.** Let `H` be a nontrivial `d`-uniform hypergraph on `V`
(`|V| = n`) with `d ≤ n / 2` and `m = |H|` edges. Then there exists `t ≤ min(d, 1 + log₂ m)`
such that the `t`-skeleton `H^(t)` is a nontrivial `t`-uniform hypergraph. -/
theorem prop_skeleton [Fintype V] {H : Finset (Finset V)} {d : ℕ}
    (hunif : ∀ E ∈ H, #E = d) (hnt : IsNontrivialUniform H d) (hdn : 2 * d ≤ Fintype.card V) :
    ∃ t : ℕ, t ≤ d ∧ (t : ℝ) ≤ 1 + Real.logb 2 (#H : ℝ) ∧
      IsNontrivialUniform (hypSkeleton H t) t := by
  rcases hnt with ⟨hne, hnc⟩
  have hmpos : 0 < #H := card_pos.mpr hne
  have hlog_le : (Nat.log 2 #H : ℝ) ≤ Real.logb 2 (#H : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hmpos)]
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hmpos.ne'
  set t₀ := Nat.log 2 #H + 1
  by_cases hdt : d ≤ t₀
  · refine ⟨d, le_rfl, ?_, ?_, ?_⟩
    · have : (d : ℝ) ≤ (t₀ : ℝ) := Nat.cast_le.mpr hdt
      push_cast [t₀] at this
      linarith
    · obtain ⟨E, hE⟩ := hne
      exact ⟨E, mem_hypSkeleton.mpr ⟨hunif E hE, E, hE, Subset.rfl⟩⟩
    · have hsk : hypSkeleton H d = H := by
        ext F
        rw [mem_hypSkeleton]
        constructor
        · rintro ⟨hFd, E, hEH, hFE⟩
          have hEq : F = E := eq_of_subset_of_card_le hFE (by rw [hFd, hunif E hEH])
          rwa [hEq]
        · intro hFH
          exact ⟨hunif F hFH, F, hFH, Subset.rfl⟩
      rwa [hsk]
  · refine ⟨t₀, by omega, ?_, ?_, ?_⟩
    · push_cast [t₀]
      linarith
    · obtain ⟨E, hE⟩ := hne
      have hsub : t₀ ≤ #E := by rw [hunif E hE]; omega
      obtain ⟨F, hFE, hFt⟩ := exists_subset_card_eq hsub
      exact ⟨F, mem_hypSkeleton.mpr ⟨hFt, E, hE, hFE⟩⟩
    · intro heq
      have hcard_eq : #(hypSkeleton H t₀) = (Fintype.card V).choose t₀ := by
        rw [heq, card_powersetCard, card_univ]
      have hbound := card_hypSkeleton_le (t := t₀) hunif
      rw [hcard_eq] at hbound
      have hlt : #H < 2 ^ t₀ := Nat.lt_pow_succ_log_self (by norm_num) #H
      have hbin := lem_effect_on_tuples_b_card (d := d) (m := Fintype.card V) (by omega) t₀
      have hpow : 2 ^ t₀ * d ^ t₀ ≤ (Fintype.card V) ^ t₀ := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hdn t₀
      have h2ch : 2 ^ t₀ * d.choose t₀ ≤ (Fintype.card V).choose t₀ := by
        have hnpos : 0 < (Fintype.card V) ^ t₀ := Nat.pow_pos (by omega)
        refine Nat.le_of_mul_le_mul_right ?_ hnpos
        calc 2 ^ t₀ * d.choose t₀ * (Fintype.card V) ^ t₀
            = 2 ^ t₀ * (d.choose t₀ * (Fintype.card V) ^ t₀) := by ring
          _ ≤ 2 ^ t₀ * (d ^ t₀ * (Fintype.card V).choose t₀) := Nat.mul_le_mul_left _ hbin
          _ = (2 ^ t₀ * d ^ t₀) * (Fintype.card V).choose t₀ := by ring
          _ ≤ (Fintype.card V) ^ t₀ * (Fintype.card V).choose t₀ := Nat.mul_le_mul_right _ hpow
          _ = (Fintype.card V).choose t₀ * (Fintype.card V) ^ t₀ := by ring
      have hchpos : 0 < (Fintype.card V).choose t₀ := Nat.choose_pos (by omega)
      have hmul : 2 ^ t₀ * (Fintype.card V).choose t₀ ≤ #H * (Fintype.card V).choose t₀ := by
        calc 2 ^ t₀ * (Fintype.card V).choose t₀
            ≤ 2 ^ t₀ * (#H * d.choose t₀) := Nat.mul_le_mul_left _ hbound
          _ = #H * (2 ^ t₀ * d.choose t₀) := by ring
          _ ≤ #H * (Fintype.card V).choose t₀ := Nat.mul_le_mul_left _ h2ch
      have hle : 2 ^ t₀ ≤ #H := Nat.le_of_mul_le_mul_right hmul hchpos
      omega

/-- Any two `t`-subsets of `S` are related by a permutation in `symOn S`. -/
private lemma exists_mem_symOn_image_eq {S A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ S)
    (hcard : #A = #B) : ∃ σ ∈ symOn S, A.image σ = B := by
  have hdiff : #(S \ A) = #(S \ B) := by
    rw [card_sdiff_of_subset hA, card_sdiff_of_subset hB, hcard]
  let e₁ : A ≃ B := Finset.equivOfCardEq hcard
  let e₂ : (S \ A : Finset V) ≃ (S \ B : Finset V) := Finset.equivOfCardEq hdiff
  let ffun : S → S := fun x ↦
    if hx : (x : V) ∈ A then ⟨(e₁ ⟨x, hx⟩ : V), hB (e₁ ⟨x, hx⟩).prop⟩
    else ⟨(e₂ ⟨x, mem_sdiff.mpr ⟨x.prop, hx⟩⟩ : V),
      (mem_sdiff.mp (e₂ ⟨x, mem_sdiff.mpr ⟨x.prop, hx⟩⟩).prop).left⟩
  let finv : S → S := fun y ↦
    if hy : (y : V) ∈ B then ⟨(e₁.symm ⟨y, hy⟩ : V), hA (e₁.symm ⟨y, hy⟩).prop⟩
    else ⟨(e₂.symm ⟨y, mem_sdiff.mpr ⟨y.prop, hy⟩⟩ : V),
      (mem_sdiff.mp (e₂.symm ⟨y, mem_sdiff.mpr ⟨y.prop, hy⟩⟩).prop).left⟩
  let f : Perm S :=
    { toFun := ffun
      invFun := finv
      left_inv := fun x ↦ by
        ext
        by_cases hx : (x : V) ∈ A
        · have hmem : (e₁ ⟨x, hx⟩ : V) ∈ B := (e₁ ⟨x, hx⟩).prop
          simp [ffun, finv, hx, hmem]
        · have hnot : (e₂ ⟨x, mem_sdiff.mpr ⟨x.prop, hx⟩⟩ : V) ∉ B :=
            (mem_sdiff.mp (e₂ ⟨x, mem_sdiff.mpr ⟨x.prop, hx⟩⟩).prop).right
          simp [ffun, finv, hx, hnot]
      right_inv := fun y ↦ by
        ext
        by_cases hy : (y : V) ∈ B
        · have hmem : (e₁.symm ⟨y, hy⟩ : V) ∈ A := (e₁.symm ⟨y, hy⟩).prop
          simp [ffun, finv, hy, hmem]
        · have hnot : (e₂.symm ⟨y, mem_sdiff.mpr ⟨y.prop, hy⟩⟩ : V) ∉ A :=
            (mem_sdiff.mp (e₂.symm ⟨y, mem_sdiff.mpr ⟨y.prop, hy⟩⟩).prop).right
          simp [ffun, finv, hy, hnot] }
  refine ⟨Perm.ofSubtype f, ofSubtype_mem_symOn f, ?_⟩
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    rw [Perm.ofSubtype_apply_of_mem f (hA hxA)]
    simp only [f, ffun, Equiv.coe_fn_mk, hxA, ↓reduceDIte]
    exact (e₁ ⟨x, hxA⟩).prop
  · intro hyB
    refine ⟨(e₁.symm ⟨y, hyB⟩ : V), (e₁.symm ⟨y, hyB⟩).prop, ?_⟩
    have hxA : (e₁.symm ⟨y, hyB⟩ : V) ∈ A := (e₁.symm ⟨y, hyB⟩).prop
    rw [Perm.ofSubtype_apply_of_mem f (hA hxA)]
    simp [f, ffun, hxA]

/-- **Lemma `lem:skeleton-defect` (Skeleton Defect Lemma).** Let `H` be a nontrivial, `r`-regular,
`d`-uniform hypergraph on `V` (`|V| = n`, nonempty) with `d ≤ n / 2` and `m = |H|` edges.
If `(7/4) log₂ m ≤ t ≤ (3/4) d`, then the relative symmetry defect of the `t`-skeleton `H^(t)` is
strictly greater than `1/4` (every defect set `T` satisfies `n < 4 * |T|`). -/
theorem lem_skeleton_defect [Fintype V] [Nonempty V] {H : Finset (Finset V)} {d r t : ℕ}
    (hunif : ∀ E ∈ H, #E = d) (hreg : ∀ x, #{E ∈ H | x ∈ E} = r)
    (hnt : IsNontrivialUniform H d) (hdn : 2 * d ≤ Fintype.card V)
    (ht_lo : (7 / 4 : ℝ) * Real.logb 2 (#H : ℝ) ≤ (t : ℝ)) (ht_hi : 4 * t ≤ 3 * d)
    {T : Finset V} (hT : IsDefectSet (hypAut (hypSkeleton H t)) T) :
    Fintype.card V < 4 * #T := by
  rcases hnt with ⟨hne, hnc⟩
  have hm_ge2 : 2 ≤ #H := by
    by_contra hlt
    have hm1 : #H = 1 := by have := card_pos.mpr hne; omega
    obtain ⟨E, rfl⟩ := card_eq_one.mp hm1
    have hEd : #E = d := hunif E (mem_singleton_self E)
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hEempty : E = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have := hreg x
        simp [hx] at this
      have hd0 : d = 0 := by rw [← hEd, hEempty, card_empty]
      apply hnc
      rw [hd0, powersetCard_zero, hEempty]
    · have hEuniv : E = univ := by
        ext x
        simp only [mem_univ, iff_true]
        have := hreg x
        by_contra hx
        simp only [filter_singleton, hx, ↓reduceIte, card_empty] at this
        omega
      have hd_eq : d = Fintype.card V := by rw [← hEd, hEuniv, card_univ]
      have hnpos : 0 < Fintype.card V := Fintype.card_pos
      omega
  have ht_ge2 : 2 ≤ t := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (#H : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hm_ge2
    have htr : (7 / 4 : ℝ) ≤ (t : ℝ) := by linarith
    by_contra hlt
    have : (t : ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
    linarith
  by_contra hle
  set S := Tᶜ
  have hScard : #S = Fintype.card V - #T := card_compl T
  have hTle : #T ≤ Fintype.card V := card_le_univ T
  have h3n : 3 * Fintype.card V ≤ 4 * #S := by omega
  -- Weakly symmetrical on a hypergraph implies strongly symmetrical (`prop_weak_is_strong`).
  have hW : WeaklySymmetrical (hypAut (hypSkeleton H t)) S := (isDefectSet_def T).mp hT
  obtain ⟨hSge2, hWpair⟩ := (weaklySymmetrical_def S).mp hW
  have hStr : StronglySymmetrical (hypAut (hypSkeleton H t)) S :=
    (stronglySymmetrical_def S).mpr
      ⟨hSge2, fun x hx y hy hxy ↦ prop_weak_is_strong (hWpair x hx y hy hxy)⟩
  have hsym : symOn S ≤ hypAut (hypSkeleton H t) := (stronglySymmetrical_iff.mp hStr).right
  -- Apply `prop_proportion` to find an edge `E ∈ H` with `|E ∩ S| ≥ (3/4) d ≥ t`.
  obtain ⟨E, hEH, hES⟩ := prop_proportion hne hunif hreg S
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h34 : (3 / 4 : ℝ) ≤ (#S : ℝ) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hnpos]
    have : (3 : ℝ) * (Fintype.card V : ℝ) ≤ 4 * (#S : ℝ) := by exact_mod_cast h3n
    linarith
  have htES : t ≤ #(E ∩ S) := by
    have h1 : (t : ℝ) ≤ (3 / 4 : ℝ) * (d : ℝ) := by
      have : (4 : ℝ) * (t : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast ht_hi
      linarith
    have h2 : (3 / 4 : ℝ) * (d : ℝ) ≤ ((#S : ℝ) / (Fintype.card V : ℝ)) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right h34 (Nat.cast_nonneg _)
    exact_mod_cast (h1.trans (h2.trans hES))
  obtain ⟨F₀, hF₀sub, hF₀card⟩ := exists_subset_card_eq htES
  have hF₀sk : F₀ ∈ hypSkeleton H t :=
    mem_hypSkeleton.mpr ⟨hF₀card, E, hEH, hF₀sub.trans inter_subset_left⟩
  -- Since `Sym(S) ≤ Aut(H^(t))`, all `t`-subsets of `S` belong to `H^(t)`.
  have hpow_sub : S.powersetCard t ⊆ hypSkeleton H t := by
    intro F hF
    rcases mem_powersetCard.mp hF with ⟨hFS, hFt⟩
    obtain ⟨σ, hσ, hσimg⟩ := exists_mem_symOn_image_eq (hF₀sub.trans inter_subset_right) hFS
      (hF₀card.trans hFt.symm)
    rw [← hσimg]
    exact (mem_hypAut.mp (hsym hσ) F₀).mpr hF₀sk
  have hcard_le : (#S).choose t ≤ #H * d.choose t := by
    calc (#S).choose t = #(S.powersetCard t) := (card_powersetCard t S).symm
      _ ≤ #(hypSkeleton H t) := card_le_card hpow_sub
      _ ≤ #H * d.choose t := card_hypSkeleton_le hunif
  -- Compare `C(|S|, t)` and `C(d, t)` using `3 d ≤ 2 |S|` and `t ≥ 2`.
  have h3d : 3 * d ≤ 2 * #S := by omega
  have hdesc : 3 ^ t * d.descFactorial t < 2 ^ t * (#S).descFactorial t := by
    have haux : ∀ k, 2 ≤ k → k ≤ d → 3 ^ k * d.descFactorial k < 2 ^ k * (#S).descFactorial k := by
      intro k hk hkd
      induction k, hk using Nat.le_induction with
      | base =>
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
        have hd2 : 2 ≤ d := hkd
        have hS2 : 2 ≤ #S := by omega
        have hstep0 : 3 * d ≤ 2 * #S := h3d
        have hstep1 : 3 * (d - 1) < 2 * (#S - 1) := by omega
        nlinarith
      | succ k hk ih =>
        rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hih := ih (by omega)
        have hstep : 3 * (d - k) ≤ 2 * (#S - k) := by omega
        have hpos : 0 < d - k := by omega
        have hpos' : 0 < 3 * (d - k) := by omega
        calc 3 ^ k * 3 * ((d - k) * d.descFactorial k)
            = (3 * (d - k)) * (3 ^ k * d.descFactorial k) := by ring
          _ < (3 * (d - k)) * (2 ^ k * (#S).descFactorial k) :=
                Nat.mul_lt_mul_of_pos_left hih hpos'
          _ ≤ (2 * (#S - k)) * (2 ^ k * (#S).descFactorial k) :=
                Nat.mul_le_mul_right _ hstep
          _ = 2 ^ k * 2 * ((#S - k) * (#S).descFactorial k) := by ring
    exact haux t ht_ge2 (by omega)
  have hch_lt : 3 ^ t * d.choose t < 2 ^ t * (#S).choose t := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    refine Nat.lt_of_mul_lt_mul_left (a := t.factorial) ?_
    linarith
  have hd_ch_pos : 0 < d.choose t := Nat.choose_pos (by omega)
  have h3lt : 3 ^ t < 2 ^ t * #H := by
    have h1 : 3 ^ t * d.choose t < 2 ^ t * #H * d.choose t := by
      calc 3 ^ t * d.choose t < 2 ^ t * (#S).choose t := hch_lt
        _ ≤ 2 ^ t * (#H * d.choose t) := Nat.mul_le_mul_left _ hcard_le
        _ = 2 ^ t * #H * d.choose t := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Contradict `(7/4) log₂ m ≤ t` via `2^11 = 2048 < 2187 = 3^7`.
  have hpow7 : (2 ^ 4) ^ t * (2 ^ 7) ^ t < (3 ^ 7) ^ t := by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hpow7_r : ((2 : ℝ) ^ (4 * t)) * ((2 : ℝ) ^ (7 * t)) < ((3 : ℝ) ^ (7 * t)) := by
    have : 2 ^ (4 * t) * 2 ^ (7 * t) < 3 ^ (7 * t) := by
      simpa only [pow_mul] using hpow7
    exact_mod_cast this
  have h3lt_r : (3 : ℝ) ^ (7 * t) < ((2 : ℝ) ^ t * (#H : ℝ)) ^ 7 := by
    have : 3 ^ (7 * t) < (2 ^ t * #H) ^ 7 := by
      rw [mul_comm 7 t, pow_mul]
      exact Nat.pow_lt_pow_left h3lt (by norm_num)
    exact_mod_cast this
  have hm_le : ((#H : ℝ)) ^ 7 ≤ (2 : ℝ) ^ (4 * t) := by
    have h4 : 7 * Real.logb 2 (#H : ℝ) ≤ (4 * t : ℝ) := by linarith
    have hrpow : (2 : ℝ) ^ (7 * Real.logb 2 (#H : ℝ)) ≤ (2 : ℝ) ^ ((4 * t : ℕ) : ℝ) := by
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h4
    rw [Real.rpow_natCast] at hrpow
    have hlogeq : (2 : ℝ) ^ (7 * Real.logb 2 (#H : ℝ)) = (#H : ℝ) ^ 7 := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (Nat.cast_pos.mpr (by omega)), show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [hlogeq] at hrpow
  have h2tpos : (0 : ℝ) < (2 : ℝ) ^ (7 * t) := by positivity
  have hfinal : ((2 : ℝ) ^ t * (#H : ℝ)) ^ 7 ≤ (2 : ℝ) ^ (4 * t) * (2 : ℝ) ^ (7 * t) := by
    rw [mul_pow, ← pow_mul, mul_comm t 7, mul_comm ((2 : ℝ) ^ (4 * t))]
    exact mul_le_mul_of_nonneg_left hm_le h2tpos.le
  linarith

end Papers.arxiv_1512_03547
