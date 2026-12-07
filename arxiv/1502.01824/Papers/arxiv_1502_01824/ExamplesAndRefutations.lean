module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, Sunny Joseph
   Kalayathankal, "Competition Graphs of Jaco Graphs and the Introduction of the Grog Number of
   a Simple Connected Graph", arXiv:1502.01824, https://arxiv.org/abs/1502.01824. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1502_01824.PathsAndCycles

/-!
# Example 1, Proposition 2.4 Squeezing Counterexample, and Refutation of Theorem 2.6

This module formalizes the counterexample family and literal disproof of the Proposition 2.4 `+ n`
squeezing branch, all 12 cases of Example 1 on `P_3`, and the refutation and standing-hypothesis
non-vacuity check for Theorem 2.6 under standard Lean axioms.

## Main declarations

- `path_squeeze_plus_n_counterexample_forall`, `not_path_squeeze_plus_n_three`,
  `not_path_squeeze_plus_n`: counterexamples and disproof of the Proposition 2.4 `+ n` squeezing
  branch.
- `example1Indicing`, `example1Digraph`, `example1Digraph_isOrientationOf`,
  `example1_orientedGrogNumber`, `grogNumber_pathGraph_three`: all 12 cases of Example 1 on `P_3`.
- `orientedGrogNumber_completeThree`, `theorem_2_6_standing_hypotheses_nonvacuous`,
  `not_theorem_2_6_on_cycleGraph`, `not_theorem_2_6`: refutation of Theorem 2.6 on `K_3` and `C_n`
  (`3 ≤ n`, including `C_4` with an induced `P_3`) plus standing-hypothesis non-vacuity.

## Source correspondence

- `main.tex` lines 146–154, 194–230, 240–282 (`arXiv:1502.01824v2`):
  - Proposition 2.4 squeezing branch (lines 146–154, 194–230):
    `path_squeeze_plus_n_counterexample_forall`, `not_path_squeeze_plus_n_three`,
    `not_path_squeeze_plus_n`.
  - Example 1 (lines 240–266): `example1Indicing`, `example1Digraph`,
    `example1Digraph_isOrientationOf`, `example1_orientedGrogNumber`, `grogNumber_pathGraph_three`.
  - Theorem 2.6 (lines 267–282): `orientedGrogNumber_completeThree`,
    `theorem_2_6_standing_hypotheses_nonvacuous`, `not_theorem_2_6_on_cycleGraph`,
    `not_theorem_2_6`.
-/

namespace Papers.arxiv_1502_01824

public section

open Finset

section PathSqueezeCounterexample

private def squeezeZeroEmb (n : ℕ) : Fin n ↪ Fin (n + 1) where
  toFun u := if u.val = 0 then ⟨0, by omega⟩ else ⟨u.val + 1, by omega⟩
  inj' u₁ u₂ heq := by
    have hu₁ := u₁.isLt
    have hu₂ := u₂.isLt
    have hval := congrArg Fin.val heq
    dsimp at hval
    by_cases h1 : u₁.val = 0 <;> by_cases h2 : u₂.val = 0 <;> simp [h1, h2] at hval
    · exact Fin.ext (h1.trans h2.symm)
    · exact Fin.ext (by omega)

private lemma squeezeZeroEmb_val {n : ℕ} (u : Fin n) :
    (squeezeZeroEmb n u).val = if u.val = 0 then 0 else u.val + 1 := by
  change (if u.val = 0 then (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) else
    ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩).val = _
  split_ifs <;> rfl

private def squeezeZeroEquiv (n : ℕ) (hn : 2 ≤ n) :
    Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))) :=
  let toFun : Fin (n + 1) → Fin (n + 1) := fun x ↦
    if x.val = 0 then ⟨0, by omega⟩
    else if x.val = 1 then ⟨n, by omega⟩
    else ⟨x.val - 1, by omega⟩
  let invFun : Fin (n + 1) → Fin (n + 1) := fun y ↦
    if y.val = 0 then ⟨0, by omega⟩
    else if hy : y.val = n then ⟨1, by omega⟩
    else ⟨y.val + 1, by have := y.isLt; omega⟩
  have hto : ∀ x, (toFun x).val =
      if x.val = 0 then 0 else if x.val = 1 then n else x.val - 1 := fun x ↦ by
    dsimp [toFun]; split_ifs <;> rfl
  have hinv : ∀ y, (invFun y).val =
      if y.val = 0 then 0 else if y.val = n then 1 else y.val + 1 := fun y ↦ by
    dsimp [invFun]; split_ifs <;> rfl
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        have hx := x.isLt; ext; rw [hinv, hto]
        by_cases hx0 : x.val = 0
        · simp [hx0]
        · by_cases hx1 : x.val = 1
          · simp [hx1, show n ≠ 0 by omega]
          · simp [hx0, hx1, show x.val - 1 ≠ 0 by omega, show x.val - 1 ≠ n by omega]; omega
      right_inv := fun y ↦ by
        have hy := y.isLt; ext; rw [hto, hinv]
        by_cases hy0 : y.val = 0
        · simp [hy0]
        · by_cases hyn : y.val = n
          · simp [hyn, show n ≠ 0 by omega]
          · simp [hy0, hyn] }
  e.trans (finCongr (Fintype.card_fin (n + 1)).symm)

private lemma squeezeZeroEquiv_val {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1)) :
    (squeezeZeroEquiv n hn x).val =
      if x.val = 0 then 0 else if x.val = 1 then n else x.val - 1 := by
  simp only [squeezeZeroEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.coe_fn_mk]
  dsimp; split_ifs <;> rfl

private lemma squeezeZeroEquiv_symm_val {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (Fintype.card (Fin (n + 1)))) :
    ((squeezeZeroEquiv n hn).symm y).val =
      if y.val = 0 then 0 else if y.val = n then 1 else y.val + 1 := by
  simp only [squeezeZeroEquiv, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.coe_fn_symm_mk]
  dsimp; split_ifs <;> rfl

private def squeezeZeroDigraph (n : ℕ) (hn : 3 ≤ n) (D : Digraph (Fin n)) :
    Digraph (Fin (n + 1)) where
  Adj x y :=
    (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2) ∨
      (∃ u v : Fin n, s(u, v) ≠ s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∧
        squeezeZeroEmb n u = x ∧ squeezeZeroEmb n v = y ∧ D.Adj u v)

private lemma squeezeZeroEmb_ne_one {n : ℕ} (u : Fin n) : (squeezeZeroEmb n u).val ≠ 1 := by
  rw [squeezeZeroEmb_val]; split_ifs <;> omega

private lemma squeezeZeroDigraph_path_of_adj {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph n)) {x y : Fin (n + 1)}
    (h : (squeezeZeroDigraph n hn D).Adj x y) : (SimpleGraph.pathGraph (n + 1)).Adj x y := by
  rcases h with ⟨hx0, hy1⟩ | ⟨hx1, hy2⟩ | ⟨u, v, hne_edge, rfl, rfl, huv⟩
  · rw [SimpleGraph.pathGraph_adj]; left; omega
  · rw [SimpleGraph.pathGraph_adj]; left; omega
  · have hP := hD.adj_of_adj huv
    rw [SimpleGraph.pathGraph_adj] at hP ⊢
    have hu0 : u.val ≠ 0 := fun h ↦ by
      have hv1 : v.val = 1 := by omega
      exact hne_edge (by rw [show u = ⟨0, by omega⟩ from Fin.ext h,
        show v = ⟨1, by omega⟩ from Fin.ext hv1])
    have hv0 : v.val ≠ 0 := fun h ↦ by
      have hu1 : u.val = 1 := by omega
      exact hne_edge (by rw [show u = ⟨1, by omega⟩ from Fin.ext hu1,
        show v = ⟨0, by omega⟩ from Fin.ext h, Sym2.eq_swap])
    simp only [squeezeZeroEmb_val, hu0, hv0, ↓reduceIte]; omega

private lemma squeezeZeroDigraph_of_lt {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (SimpleGraph.pathGraph n))
    {x y : Fin (n + 1)} (hlt : x.val + 1 = y.val) :
    (squeezeZeroDigraph n hn D).Adj x y ∨ (squeezeZeroDigraph n hn D).Adj y x := by
  by_cases hx0 : x.val = 0
  · exact .inl (.inl ⟨hx0, by omega⟩)
  · by_cases hx1 : x.val = 1
    · exact .inl (.inr (.inl ⟨hx1, by omega⟩))
    · let u : Fin n := ⟨x.val - 1, by have := y.isLt; omega⟩
      let v : Fin n := ⟨y.val - 1, by have := y.isLt; omega⟩
      have hne_e : s(u, v) ≠ s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val h1; dsimp [u] at this; omega
        · have := congrArg Fin.val h2; dsimp [v] at this; omega
      have heu : squeezeZeroEmb n u = x := by
        ext; rw [squeezeZeroEmb_val]; dsimp [u]; split_ifs <;> omega
      have hev : squeezeZeroEmb n v = y := by
        ext; rw [squeezeZeroEmb_val]; dsimp [v]; split_ifs <;> omega
      have hadj_n : (SimpleGraph.pathGraph n).Adj u v := by
        rw [SimpleGraph.pathGraph_adj]; left; dsimp [u, v]; omega
      rcases hD.adj_or_adj_of_adj hadj_n with h1 | h2
      · exact .inl (.inr (.inr ⟨u, v, hne_e, heu, hev, h1⟩))
      · exact .inr (.inr (.inr ⟨v, u, Sym2.eq_swap.symm ▸ hne_e, hev, heu, h2⟩))

private theorem squeezeZeroDigraph_isOrientationOf {n : ℕ} (hn : 3 ≤ n)
    {D : Digraph (Fin n)} (hD : D.IsOrientationOf (SimpleGraph.pathGraph n)) :
    (squeezeZeroDigraph n hn D).IsOrientationOf (SimpleGraph.pathGraph (n + 1)) := by
  refine ⟨?_, ?_⟩
  · rintro x y (⟨_, hy1⟩ | ⟨hx1, _⟩ | ⟨u, v, _, rfl, rfl, huv⟩)
      (⟨_, hx1'⟩ | ⟨hy1', _⟩ | ⟨u', v', _, hu', hv', hvu⟩)
    · omega
    · omega
    · exact squeezeZeroEmb_ne_one u' (by rw [hu', hy1])
    · omega
    · omega
    · exact squeezeZeroEmb_ne_one v' (by rw [hv', hx1])
    · exact squeezeZeroEmb_ne_one u (by rw [hx1'])
    · exact squeezeZeroEmb_ne_one v (by rw [hy1'])
    · obtain rfl := (squeezeZeroEmb n).injective hv'
      obtain rfl := (squeezeZeroEmb n).injective hu'
      exact hD.1.not_adj_symm huv hvu
  · ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact squeezeZeroDigraph_path_of_adj hn hD h1
      · exact (squeezeZeroDigraph_path_of_adj hn hD h2).symm
    · intro hxy
      refine ⟨hxy.ne, ?_⟩
      rw [SimpleGraph.pathGraph_adj] at hxy
      rcases hxy with hlt | hgt
      · exact squeezeZeroDigraph_of_lt hn hD hlt
      · exact (squeezeZeroDigraph_of_lt hn hD hgt).symm

private theorem squeezeZeroDigraph_compat {n : ℕ} (hn : 3 ≤ n) (D : Digraph (Fin n))
    (u v : Fin n) (hne : s(u, v) ≠ s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)) :
    (squeezeZeroDigraph n hn D).Adj (squeezeZeroEmb n u) (squeezeZeroEmb n v) ↔ D.Adj u v := by
  constructor
  · rintro (⟨_, hv1⟩ | ⟨hu1, _⟩ | ⟨u', v', _, hu', hv', huv⟩)
    · exact False.elim (squeezeZeroEmb_ne_one v hv1)
    · exact False.elim (squeezeZeroEmb_ne_one u hu1)
    · obtain rfl := (squeezeZeroEmb n).injective hu'
      obtain rfl := (squeezeZeroEmb n).injective hv'
      exact huv
  · intro huv
    exact .inr (.inr ⟨u, v, hne, rfl, rfl, huv⟩)

/-- For every `n ≥ 3`, squeezing `v_{n+1}` between `v_1` and its neighbor in `P_n` gives a valid
squeezing extension (preserving `D` on all untouched edges) where `v_p = v_1` yet every valid
strategy `strat'` has `residualPop` increasing by `n - 1 ≠ n`. -/
theorem path_squeeze_plus_n_counterexample_forall (n : ℕ) (hn : 3 ≤ n) :
    ∃ (D : Digraph (Fin n)) (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
      (strat : List (Fin n × Finset (Fin n)))
      (D' : Digraph (Fin (n + 1))) (ι' : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
      (strat' : List (Fin (n + 1) × Finset (Fin (n + 1))))
      (e : Fin n ↪ Fin (n + 1)) (v_p v_q : Fin n),
      D.IsOrientationOf (SimpleGraph.pathGraph n) ∧
      IsValidStrategy D ι strat ∧
      D'.IsOrientationOf (SimpleGraph.pathGraph (n + 1)) ∧
      IsValidStrategy D' ι' strat' ∧
      (SimpleGraph.pathGraph n).Adj v_p v_q ∧
      ¬ isPathEndpoint (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) ∧
      (SimpleGraph.pathGraph (n + 1)).Adj
        (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_p) ∧
      (SimpleGraph.pathGraph (n + 1)).Adj
        (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_q) ∧
      (∀ u, e u ≠ ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) ∧
      (∀ u v, (SimpleGraph.pathGraph n).Adj u v → s(u, v) ≠ s(v_p, v_q) →
        (SimpleGraph.pathGraph (n + 1)).Adj (e u) (e v)) ∧
      (∀ u v, s(u, v) ≠ s(v_p, v_q) → (D'.Adj (e u) (e v) ↔ D.Adj u v)) ∧
      (∀ u, (ι' (e u)).val = (ι u).val) ∧
      v_p = ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
      residualPop D ι strat = n * (n + 1) / 2 - 2 * (n - 1) ∧
      residualPop D' ι' strat' = residualPop D ι strat + (n - 1) ∧
      (∀ st', IsValidStrategy D' ι' st' →
        residualPop D' ι' st' = residualPop D ι strat + (n - 1) ∧
          residualPop D' ι' st' ≠ residualPop D ι strat + n) := by
  obtain ⟨D, hD⟩ := (SimpleGraph.pathGraph n).exists_isOrientationOf
  let D' := squeezeZeroDigraph n hn D
  have hD' : D'.IsOrientationOf (SimpleGraph.pathGraph (n + 1)) :=
    squeezeZeroDigraph_isOrientationOf hn hD
  let ι : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let ι' := squeezeZeroEquiv n (by omega)
  obtain ⟨strat, hstrat⟩ := exists_validStrategy D ι
  obtain ⟨strat', hstrat'⟩ := exists_validStrategy D' ι'
  let e := squeezeZeroEmb n
  let v_p : Fin n := ⟨0, by omega⟩
  let v_q : Fin n := ⟨1, by omega⟩
  have hvnew : ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩ = ⟨1, by omega⟩ := by
    ext
    dsimp [ι']
    rw [squeezeZeroEquiv_symm_val]
    dsimp
    split_ifs <;> omega
  have hvnew_int : ¬ isPathEndpoint (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) := by
    rw [hvnew, isPathEndpoint_iff]; dsimp; omega
  have hadj_pq : (SimpleGraph.pathGraph n).Adj v_p v_q := by
    rw [SimpleGraph.pathGraph_adj]; left; rfl
  have hep : e v_p = ⟨0, by omega⟩ := by
    ext; dsimp [e]; rw [squeezeZeroEmb_val]; simp [v_p]
  have heq_v : e v_q = ⟨2, by omega⟩ := by
    ext; dsimp [e]; rw [squeezeZeroEmb_val]; simp [v_q]
  have hadj_p : (SimpleGraph.pathGraph (n + 1)).Adj
      (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_p) := by
    rw [hvnew, hep, SimpleGraph.pathGraph_adj]; right; rfl
  have hadj_q : (SimpleGraph.pathGraph (n + 1)).Adj
      (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_q) := by
    rw [hvnew, heq_v, SimpleGraph.pathGraph_adj]; left; rfl
  have hne_new : ∀ u, e u ≠ ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩ := fun u h ↦ by
    rw [hvnew] at h
    exact squeezeZeroEmb_ne_one u (congrArg Fin.val h)
  have hadj_other : ∀ u v, (SimpleGraph.pathGraph n).Adj u v → s(u, v) ≠ s(v_p, v_q) →
      (SimpleGraph.pathGraph (n + 1)).Adj (e u) (e v) := by
    intro u v huv hne
    rw [SimpleGraph.pathGraph_adj] at huv ⊢
    have h0u : u.val ≠ 0 := by
      intro hu0
      have hv1 : v.val = 1 := by omega
      apply hne
      rw [show u = v_p from Fin.ext hu0, show v = v_q from Fin.ext hv1]
    have h0v : v.val ≠ 0 := by
      intro hv0
      have hu1 : u.val = 1 := by omega
      apply hne
      rw [show u = v_q from Fin.ext hu1, show v = v_p from Fin.ext hv0, Sym2.eq_swap]
    dsimp [e]
    simp only [squeezeZeroEmb_val, h0u, h0v, ↓reduceIte]
    omega
  have hD_compat : ∀ u v, s(u, v) ≠ s(v_p, v_q) → (D'.Adj (e u) (e v) ↔ D.Adj u v) :=
    fun u v hne ↦ squeezeZeroDigraph_compat hn D u v hne
  have hι_compat : ∀ u, (ι' (e u)).val = (ι u).val := fun u ↦ by
    dsimp [ι, ι', e]
    simp only [squeezeZeroEquiv_val, squeezeZeroEmb_val]
    by_cases hu0 : u.val = 0
    · simp [hu0]
    · simp [hu0]
  have hv_p_eq : v_p = ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
    ext; simp [ι, v_p]
  have hres_n := pathGraph_exit_residualPop hn hD ι hstrat
  have hv1_end : isPathEndpoint (ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) := by
    rw [isPathEndpoint_iff]; left; simp [ι]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv1_end h)] at hres_n
  have hres_n1 := path_squeeze_extension_residualPop hn hD ι hstrat hD' ι' hstrat' e
    hadj_pq hvnew_int hadj_p hadj_q hne_new hadj_other hι_compat
  have hall : ∀ st', IsValidStrategy D' ι' st' →
      residualPop D' ι' st' = residualPop D ι strat + (n - 1) ∧
        residualPop D' ι' st' ≠ residualPop D ι strat + n := by
    intro st' hst'
    have heq := path_squeeze_extension_residualPop hn hD ι hstrat hD' ι' hst' e
      hadj_pq hvnew_int hadj_p hadj_q hne_new hadj_other hι_compat
    exact ⟨heq, by omega⟩
  exact ⟨D, ι, strat, D', ι', strat', e, v_p, v_q, hD, hstrat, hD', hstrat',
    hadj_pq, hvnew_int, hadj_p, hadj_q, hne_new, hadj_other, hD_compat, hι_compat, hv_p_eq,
    hres_n, hres_n1, hall⟩

/-- Concrete `n = 3` counterexample to the `+ n` path-squeezing branch: `v_p = v_1`,
yet `residualPop D' ι' strat' = 4 ≠ 2 + 3` for every valid strategy `strat'`. -/
theorem not_path_squeeze_plus_n_three :
    ∃ (D : Digraph (Fin 3)) (ι : Fin 3 ≃ Fin (Fintype.card (Fin 3)))
      (strat : List (Fin 3 × Finset (Fin 3)))
      (D' : Digraph (Fin 4)) (ι' : Fin 4 ≃ Fin (Fintype.card (Fin 4)))
      (strat' : List (Fin 4 × Finset (Fin 4)))
      (e : Fin 3 ↪ Fin 4) (v_p v_q : Fin 3),
      D.IsOrientationOf (SimpleGraph.pathGraph 3) ∧
      IsValidStrategy D ι strat ∧
      D'.IsOrientationOf (SimpleGraph.pathGraph 4) ∧
      IsValidStrategy D' ι' strat' ∧
      (SimpleGraph.pathGraph 3).Adj v_p v_q ∧
      ¬ isPathEndpoint (ι'.symm ⟨3, by rw [Fintype.card_fin]; omega⟩) ∧
      (SimpleGraph.pathGraph 4).Adj
        (ι'.symm ⟨3, by rw [Fintype.card_fin]; omega⟩) (e v_p) ∧
      (SimpleGraph.pathGraph 4).Adj
        (ι'.symm ⟨3, by rw [Fintype.card_fin]; omega⟩) (e v_q) ∧
      (∀ u, e u ≠ ι'.symm ⟨3, by rw [Fintype.card_fin]; omega⟩) ∧
      (∀ u v, (SimpleGraph.pathGraph 3).Adj u v → s(u, v) ≠ s(v_p, v_q) →
        (SimpleGraph.pathGraph 4).Adj (e u) (e v)) ∧
      (∀ u v, s(u, v) ≠ s(v_p, v_q) → (D'.Adj (e u) (e v) ↔ D.Adj u v)) ∧
      (∀ u, (ι' (e u)).val = (ι u).val) ∧
      v_p = ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩ ∧
      residualPop D ι strat = 2 ∧
      residualPop D' ι' strat' = 4 ∧
      residualPop D' ι' strat' ≠ residualPop D ι strat + 3 := by
  obtain ⟨D, ι, strat, D', ι', strat', e, v_p, v_q, hD, hstrat, hD', hstrat',
    hadj_pq, hvnew_int, hadj_p, hadj_q, hne_new, hadj_other, hD_compat, hι_compat, hv_p_eq,
    hres, hres', hall⟩ := path_squeeze_plus_n_counterexample_forall 3 (by omega)
  refine ⟨D, ι, strat, D', ι', strat', e, v_p, v_q, hD, hstrat, hD', hstrat',
    hadj_pq, hvnew_int, hadj_p, hadj_q, hne_new, hadj_other, hD_compat, hι_compat, hv_p_eq,
    ?_, ?_, (hall strat' hstrat').2⟩
  · omega
  · omega

/-- Disproof of the literal `+ n` path-squeezing branch under all hypotheses (including
edge-orientation compatibility on untouched edges and existential quantification over `strat'`). -/
theorem not_path_squeeze_plus_n :
    ¬ ∀ (n : ℕ) (hn : 3 ≤ n)
      (D : Digraph (Fin n)) (ι : Fin n ≃ Fin (Fintype.card (Fin n)))
      (strat : List (Fin n × Finset (Fin n)))
      (D' : Digraph (Fin (n + 1))) (ι' : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
      (e : Fin n ↪ Fin (n + 1)) (v_p v_q : Fin n),
      D.IsOrientationOf (SimpleGraph.pathGraph n) →
      IsValidStrategy D ι strat →
      D'.IsOrientationOf (SimpleGraph.pathGraph (n + 1)) →
      (SimpleGraph.pathGraph n).Adj v_p v_q →
      ¬ isPathEndpoint (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) →
      (SimpleGraph.pathGraph (n + 1)).Adj
        (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_p) →
      (SimpleGraph.pathGraph (n + 1)).Adj
        (ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) (e v_q) →
      (∀ u, e u ≠ ι'.symm ⟨n, by rw [Fintype.card_fin]; omega⟩) →
      (∀ u v, (SimpleGraph.pathGraph n).Adj u v → s(u, v) ≠ s(v_p, v_q) →
        (SimpleGraph.pathGraph (n + 1)).Adj (e u) (e v)) →
      (∀ u v, s(u, v) ≠ s(v_p, v_q) → (D'.Adj (e u) (e v) ↔ D.Adj u v)) →
      (∀ u, (ι' (e u)).val = (ι u).val) →
      ∃ strat' : List (Fin (n + 1) × Finset (Fin (n + 1))),
        IsValidStrategy D' ι' strat' ∧
          (residualPop D' ι' strat' = residualPop D ι strat + n ↔
            v_p = ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩ ∨
              v_q = ι.symm ⟨0, by rw [Fintype.card_fin]; omega⟩) := by
  intro h
  obtain ⟨D, ι, strat, D', ι', _, e, v_p, v_q, hD, hstrat, hD', _,
    hadj_pq, hvnew_int, hadj_p, hadj_q, hne_new, hadj_other, hD_compat, hι_compat, hv_p_eq,
    _, _, hall⟩ := path_squeeze_plus_n_counterexample_forall 3 (by omega)
  obtain ⟨st', hst', hiff⟩ := h 3 (by omega) D ι strat D' ι' e v_p v_q
    hD hstrat hD' hadj_pq hvnew_int hadj_p hadj_q hne_new hadj_other hD_compat hι_compat
  exact (hall st' hst').2 (hiff.mpr (.inl hv_p_eq))

end PathSqueezeCounterexample

section Example1

private def example1PermFin3 (k : Fin 12) : Fin 3 ≃ Fin 3 :=
  match k.val with
  | 0 | 1 | 2 => Equiv.refl (Fin 3)
  | 3 | 4 | 5 => Equiv.swap (1 : Fin 3) 2
  | 6 | 7 | 8 => Equiv.swap (0 : Fin 3) 1
  | 9 =>
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  | 10 =>
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  | _ =>
    { toFun := ![2, 1, 0]
      invFun := ![2, 1, 0]
      left_inv := by decide
      right_inv := by decide }

/-- The vertex indexing (`v_1, v_2, v_3`) for case `k` (`0`-based for the 12 labelled
orientations of `SimpleGraph.pathGraph 3` up to path reversal). -/
def example1Indicing (k : Fin 12) : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
  (example1PermFin3 k).trans (finCongr (Fintype.card_fin 3).symm)

private def example1AdjBool (k : Fin 12) (u v : Fin 3) : Bool :=
  match k.val with
  | 1 | 4 | 7 => (u == 0 && v == 1) || (u == 2 && v == 1)
  | 2 | 5 | 8 => (u == 1 && v == 0) || (u == 1 && v == 2)
  | _ => (u == 0 && v == 1) || (u == 1 && v == 2)

/-- The oriented digraph on `Fin 3` for case `k` (`0`-based for the 12 labelled orientations of
`SimpleGraph.pathGraph 3` up to path reversal). -/
def example1Digraph (k : Fin 12) : Digraph (Fin 3) where
  Adj u v := example1AdjBool k u v = true

private instance (k : Fin 12) : DecidableRel (example1Digraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (example1AdjBool k u v = true))

/-- Every digraph `example1Digraph k` is an orientation of `SimpleGraph.pathGraph 3`. -/
theorem example1Digraph_isOrientationOf (k : Fin 12) :
    (example1Digraph k).IsOrientationOf (SimpleGraph.pathGraph 3) := by
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · fin_cases k <;> fin_cases u <;> fin_cases v <;>
      simp [example1Digraph, example1AdjBool] at huv hvu
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj,
      example1Digraph]
    fin_cases k <;> fin_cases u <;> fin_cases v <;> decide

/-- Exact oriented grog number for each of the 12 labelled orientations of `P_3` (`4` for cases
7, 8, 9, 11—i.e., `0`-based indices `6, 7, 8, 10`—and `2` otherwise), proved via
`pathGraph_orientedGrogNumber` (`orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph`). -/
theorem example1_orientedGrogNumber (k : Fin 12) :
    orientedGrogNumber (example1Digraph k) (example1Indicing k) =
      if k ∈ ({6, 7, 8, 10} : Finset (Fin 12)) then 4 else 2 := by
  rw [pathGraph_orientedGrogNumber (n := 3) (by omega)
    (example1Digraph_isOrientationOf k) (example1Indicing k)]
  fin_cases k <;> decide

/-- The grog number of `P_3` is `2`. -/
theorem grogNumber_pathGraph_three : grogNumber (SimpleGraph.pathGraph 3) = 2 := by
  simpa using grogNumber_pathGraph (n := 3) (by omega)

end Example1

section Theorem26Refutation

/-- Every orientation and every vertex indexing of `K_3` (`⊤ : SimpleGraph (Fin 3)`) yields
`orientedGrogNumber = 2`, derived via `cycleGraph_orientedGrogNumber`
(`orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph`). -/
theorem orientedGrogNumber_completeThree (ι : Fin 3 ≃ Fin (Fintype.card (Fin 3)))
    {D : Digraph (Fin 3)} (hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin 3))) :
    orientedGrogNumber D ι = 2 := by
  rw [← SimpleGraph.cycleGraph_three_eq_top] at hD
  simpa using cycleGraph_orientedGrogNumber (n := 3) (by omega) hD ι

/-- Standing-hypothesis non-vacuity witness: both `K_3` (`⊤ : SimpleGraph (Fin 3)`) and `C_4`
(`SimpleGraph.cycleGraph 4`, which contains an induced `P_3`) are finite connected simple graphs
on at least `3` vertices admitting orientations and vertex indexings. -/
theorem theorem_2_6_standing_hypotheses_nonvacuous :
    ((⊤ : SimpleGraph (Fin 3)).Connected ∧ 3 ≤ Fintype.card (Fin 3) ∧
      (∃ D : Digraph (Fin 3), D.IsOrientationOf (⊤ : SimpleGraph (Fin 3))) ∧
      Nonempty (Fin 3 ≃ Fin (Fintype.card (Fin 3)))) ∧
    ((SimpleGraph.cycleGraph 4).Connected ∧ 3 ≤ Fintype.card (Fin 4) ∧
      (∃ D : Digraph (Fin 4), D.IsOrientationOf (SimpleGraph.cycleGraph 4)) ∧
      Nonempty (Fin 4 ≃ Fin (Fintype.card (Fin 4))) ∧
      Nonempty (SimpleGraph.pathGraph 3 ≃g
        (SimpleGraph.cycleGraph 4).induce {x : Fin 4 | x.val < 3})) := by
  refine ⟨⟨SimpleGraph.connected_top, by decide,
    (⊤ : SimpleGraph (Fin 3)).exists_isOrientationOf,
    ⟨finCongr (Fintype.card_fin 3).symm⟩⟩,
    ⟨SimpleGraph.connected_cycleGraph_add_one, by decide,
      (SimpleGraph.cycleGraph 4).exists_isOrientationOf,
      ⟨finCongr (Fintype.card_fin 4).symm⟩, ⟨?_⟩⟩⟩
  refine
    { toFun := fun u ↦ ⟨⟨u.val, by omega⟩, by simp⟩
      invFun := fun v ↦ ⟨v.1.val, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }

/-- Every cycle graph `C_n` (`3 ≤ n`, including `C_3 = K_3` and `C_4`) has constant
`orientedGrogNumber` across all orientations and vertex indexings. -/
theorem not_theorem_2_6_on_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∀ (ι₁ ι₂ : Fin n ≃ Fin (Fintype.card (Fin n))) (D₁ D₂ : Digraph (Fin n)),
      D₁.IsOrientationOf (SimpleGraph.cycleGraph n) →
      D₂.IsOrientationOf (SimpleGraph.cycleGraph n) →
      orientedGrogNumber D₁ ι₁ = orientedGrogNumber D₂ ι₂ := by
  intro ι₁ ι₂ D₁ D₂ hD₁ hD₂
  rw [cycleGraph_orientedGrogNumber hn hD₁ ι₁, cycleGraph_orientedGrogNumber hn hD₂ ι₂]

/-- Disproof of universal non-constancy: it is false that every finite simple connected graph on
`n ≥ 3` vertices admits two distinct orientation/indexing pairs with distinct `orientedGrogNumber`s
(refuted on `K_3 = ⊤ : SimpleGraph (Fin 3)` and on every `cycleGraph n` with `3 ≤ n`). -/
theorem not_theorem_2_6 :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected → 3 ≤ Fintype.card V →
      ∃ (ι₁ ι₂ : V ≃ Fin (Fintype.card V)) (D₁ D₂ : Digraph V),
        D₁.IsOrientationOf G ∧ D₂.IsOrientationOf G ∧ (D₁ ≠ D₂ ∨ ι₁ ≠ ι₂) ∧
          orientedGrogNumber D₁ ι₁ ≠ orientedGrogNumber D₂ ι₂ := by
  intro h
  obtain ⟨ι₁, ι₂, D₁, D₂, hD₁, hD₂, _, hne⟩ :=
    h (Fin 3) (⊤ : SimpleGraph (Fin 3)) SimpleGraph.connected_top (by decide)
  rw [orientedGrogNumber_completeThree ι₁ hD₁, orientedGrogNumber_completeThree ι₂ hD₂] at hne
  exact hne rfl

end Theorem26Refutation

end

end Papers.arxiv_1502_01824
