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

/-!
# Section 2.4: Biregular Digraphs and Symmetry Defect

Proposition `prop:digraph-indep` and Corollary `cor:reg-defect` (`main.tex:1196–1236`) of Babai,
*Graph Isomorphism in Quasipolynomial Time*.

A digraph on `V` is a relation `E : V → V → Prop`; it is *biregular* if all out-degrees are equal
and all in-degrees are equal. Its automorphism group `digraphAut E` is the automorphism group of
the binary relational structure `(V; E)` (Definition `def:rel-defect`).

## Main declarations

- `prop_digraph_indep`: a nonempty biregular digraph has no independent set of size `> n / 2`.
- `cor_reg_defect`: **repaired** Corollary `cor:reg-defect`: for `n ≥ 4` with `n ≠ 5`, a nontrivial
  irreflexive biregular digraph has relative symmetry defect `≥ 1/2`.
- `cor_reg_defect_counterexample`: the Corollary **as stated** (for `n ≥ 4`) fails for `n = 5`:
  the disjoint union of a directed triangle and a directed 2-cycle has symmetry defect `2 < 5/2`.

The source proof uses that `Alt(A)` acting on a weakly symmetrical set `A` with `|A| ≥ 3` makes
`A` independent in `X` or in its irreflexive complement. That fails for `|A| = 3`, where
`Alt(A)` is cyclic and a directed triangle on `A` is invariant; this is exactly the counterexample.
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

variable {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

/-- The out-degree of `u` (exposed for evaluation by `decide`). -/
@[expose] def outDeg (u : V) : ℕ := #{v | E u v}

/-- The in-degree of `v` (exposed for evaluation by `decide`). -/
@[expose] def inDeg (v : V) : ℕ := #{u | E u v}

/-- A digraph is *biregular* if all vertices have the same out-degree and the same in-degree. -/
def IsBiregular : Prop := ∃ d d' : ℕ, (∀ u, outDeg E u = d) ∧ ∀ v, inDeg E v = d'

/-- `A` is *independent* if it spans no edges (in particular no loops). Exposed for `decide`. -/
@[expose] def IsIndependent (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, ¬E a b

/-- The irreflexive complement `V × V \ (diag(V) ∪ E)`. -/
def irreflCompl (u v : V) : Prop := u ≠ v ∧ ¬E u v

instance : DecidableRel (irreflCompl E) := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬E u v))

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
/-- The automorphism group of the digraph `(V; E)`, as a binary relational structure. -/
def digraphAut : Subgroup (Perm V) := relAut fun _ : Unit ↦ {w : Fin 2 → V | E (w 0) (w 1)}

variable {E}

omit [DecidableEq V] in
theorem isBiregular_iff :
    IsBiregular E ↔ ∃ d d' : ℕ, (∀ u, outDeg E u = d) ∧ ∀ v, inDeg E v = d' := Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
theorem isIndependent_iff {A : Finset V} : IsIndependent E A ↔ ∀ a ∈ A, ∀ b ∈ A, ¬E a b :=
  Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
theorem mem_digraphAut {σ : Perm V} : σ ∈ digraphAut E ↔ ∀ u v, E (σ u) (σ v) ↔ E u v := by
  rw [digraphAut, mem_relAut]
  constructor
  · intro h u v
    simpa using h () ![u, v]
  · intro h _ w
    simpa using h (w 0) (w 1)

omit [DecidableEq V] in
theorem outDeg_eq_sum (u : V) : outDeg E u = ∑ v, if E u v then 1 else 0 := by
  rw [outDeg, card_filter]

omit [DecidableEq V] in
theorem inDeg_eq_sum (v : V) : inDeg E v = ∑ u, if E u v then 1 else 0 := by
  rw [inDeg, card_filter]

omit [DecidableEq V] in
/-- **Proposition `prop:digraph-indep`.** A nonempty biregular digraph on `n` vertices has no
independent set of size greater than `n / 2`. -/
theorem prop_digraph_indep (hne : ∃ u v, E u v) (hb : IsBiregular E) {A : Finset V}
    (hA : IsIndependent E A) : 2 * #A ≤ Fintype.card V := by
  classical
  obtain ⟨d, d', hd, hd'⟩ := hb
  obtain ⟨u₀, v₀, huv⟩ := hne
  have htot : Fintype.card V * d = Fintype.card V * d' := by
    have h1 : ∑ u : V, outDeg E u = ∑ v : V, inDeg E v := by
      simp only [outDeg_eq_sum, inDeg_eq_sum]
      exact sum_comm
    simpa [hd, hd'] using h1
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u₀⟩
  have hdd : d = d' := Nat.eq_of_mul_eq_mul_left hcard htot
  subst hdd
  have hdpos : 0 < d := by
    rw [← hd u₀, outDeg]
    exact card_pos.mpr ⟨v₀, by simpa using huv⟩
  have hkey : #A * d ≤ #Aᶜ * d := by
    calc #A * d = ∑ a ∈ A, outDeg E a := by simp [hd]
      _ = ∑ a ∈ A, ∑ v ∈ Aᶜ, if E a v then 1 else 0 := by
        refine sum_congr rfl fun a ha ↦ ?_
        rw [outDeg_eq_sum, ← sum_add_sum_compl A]
        have : ∑ v ∈ A, (if E a v then 1 else 0) = 0 :=
          sum_eq_zero fun v hv ↦ by simp [hA a ha v hv]
        rw [this, zero_add]
      _ ≤ ∑ a, ∑ v ∈ Aᶜ, if E a v then 1 else 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      _ = ∑ v ∈ Aᶜ, inDeg E v := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ ↦ (inDeg_eq_sum v).symm
      _ = #Aᶜ * d := by simp [hd']
  have := Nat.le_of_mul_le_mul_right hkey hdpos
  rw [card_compl] at this
  have := card_le_univ A
  omega

/-- The irreflexive complement of an irreflexive biregular digraph is biregular. -/
theorem IsBiregular.compl (hirr : ∀ v, ¬E v v) (hb : IsBiregular E) :
    IsBiregular (irreflCompl E) := by
  obtain ⟨d, d', hd, hd'⟩ := hb
  refine ⟨Fintype.card V - d - 1, Fintype.card V - d' - 1, fun u ↦ ?_, fun v ↦ ?_⟩
  · have hset : ({v | irreflCompl E u v} : Finset V) = ({v | ¬E u v} : Finset V).erase u := by
      ext v; simp [irreflCompl, eq_comm (a := u) (b := v), and_comm]
    have h1 := card_filter_add_card_filter_not (s := univ) (fun v ↦ E u v)
    rw [outDeg, hset, card_erase_of_mem (by simpa using hirr u)]
    rw [← hd u, outDeg]
    simp only [card_univ] at h1
    omega
  · have hset : ({u | irreflCompl E u v} : Finset V) = ({u | ¬E u v} : Finset V).erase v := by
      ext u; simp [irreflCompl, and_comm]
    have h1 := card_filter_add_card_filter_not (s := univ) (fun u ↦ E u v)
    rw [inDeg, hset, card_erase_of_mem (by simpa using hirr v)]
    rw [← hd' v, inDeg]
    simp only [card_univ] at h1
    omega

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
/-- A nontrivial digraph has an edge. -/
theorem exists_edge_of_ne_top (hnt : digraphAut E ≠ ⊤) : ∃ u v, E u v := by
  by_contra! h
  exact hnt (eq_top_iff.mpr fun σ _ ↦ mem_digraphAut.mpr fun u v ↦ by simp [h])

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
/-- A nontrivial irreflexive digraph has a non-edge between distinct vertices. -/
theorem exists_irreflCompl_of_ne_top (hirr : ∀ v, ¬E v v) (hnt : digraphAut E ≠ ⊤) :
    ∃ u v, irreflCompl E u v := by
  by_contra! h
  have hE : ∀ u v, E u v ↔ u ≠ v := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [hirr]
    · by_contra hc
      exact h u v ⟨huv, fun e ↦ hc (iff_of_true e huv)⟩
  refine hnt (eq_top_iff.mpr fun σ _ ↦ mem_digraphAut.mpr fun u v ↦ ?_)
  rw [hE, hE, Ne, Ne, σ.injective.eq_iff]

omit [Fintype V] [DecidableEq V] in
/-- In a set with at least 4 points, some point avoids three given points. -/
theorem exists_mem_ne_three {A : Finset V} (hA : 4 ≤ #A) (p q r : V) :
    ∃ c ∈ A, c ≠ p ∧ c ≠ q ∧ c ≠ r := by
  classical
  have h := le_card_sdiff {p, q, r} A
  have h3 : #({p, q, r} : Finset V) ≤ 3 := card_le_three
  obtain ⟨c, hc⟩ : (A \ {p, q, r}).Nonempty := card_pos.mp (by omega)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
  rcases hc with ⟨hcA, hcp, hcq, hcr⟩
  exact ⟨c, hcA, hcp, hcq, hcr⟩

omit [Fintype V] [DecidableRel E] in
/-- If `Alt(A) ≤ Aut(X)` with `|A| ≥ 4` (i.e. `A` is weakly symmetrical), then either all or
none of the ordered pairs of distinct points of `A` are edges. -/
theorem edge_transfer {A : Finset V} (hA : 4 ≤ #A) (hW : WeaklySymmetrical (digraphAut E) A)
    {a b a' b' : V} (ha : a ∈ A) (hb : b ∈ A) (ha' : a' ∈ A) (hb' : b' ∈ A) (hab : a ≠ b)
    (hab' : a' ≠ b') (h : E a b) : E a' b' := by
  -- change the second coordinate
  have M2 : ∀ {x y y'}, x ∈ A → y ∈ A → y' ∈ A → x ≠ y → x ≠ y' → E x y → E x y' := by
    intro x y y' hx hy hy' hxy hxy' hE
    by_cases hyy : y = y'
    · exact hyy ▸ hE
    obtain ⟨c, hc, hcx, hcy, hcy'⟩ := exists_mem_ne_three hA x y y'
    have hg := hW.cyc3_mem hy hy' hc hyy (Ne.symm hcy) (Ne.symm hcy')
    have := (mem_digraphAut.mp hg x y).mpr hE
    rwa [cyc3_apply_of_ne hxy hxy' (Ne.symm hcx), cyc3_apply_left hyy (Ne.symm hcy)] at this
  -- change the first coordinate
  have M1 : ∀ {x x' y}, x ∈ A → x' ∈ A → y ∈ A → x ≠ y → x' ≠ y → E x y → E x' y := by
    intro x x' y hx hx' hy hxy hxy' hE
    by_cases hxx : x = x'
    · exact hxx ▸ hE
    obtain ⟨c, hc, hcx, hcx', hcy⟩ := exists_mem_ne_three hA x x' y
    have hg := hW.cyc3_mem hx hx' hc hxx (Ne.symm hcx) (Ne.symm hcx')
    have := (mem_digraphAut.mp hg x y).mpr hE
    rwa [cyc3_apply_of_ne (Ne.symm hxy) (Ne.symm hxy') hcy.symm,
      cyc3_apply_left hxx (Ne.symm hcx)] at this
  obtain ⟨c, hc, hca, hca', hcb'⟩ := exists_mem_ne_three hA a a' b'
  exact M2 ha' hc hb' (Ne.symm hca') hab'
    (M1 ha ha' hc (Ne.symm hca) (Ne.symm hca') (M2 ha hb hc hab (Ne.symm hca) h))

/-- **Corollary `cor:reg-defect` (repaired: `n ≥ 4` and `n ≠ 5`).** Let `X = (V, E)` be a
nontrivial irreflexive biregular digraph with `n ≥ 4` and `n ≠ 5` vertices. Then the relative
symmetry defect of `X` is at least `1/2`: every `T` with `V \ T` weakly symmetrical for `Aut(X)`
has `n ≤ 2 |T|`. The source states this for all `n ≥ 4`; it fails for `n = 5`
(`cor_reg_defect_counterexample`). -/
theorem cor_reg_defect (hirr : ∀ v, ¬E v v) (hb : IsBiregular E) (hnt : digraphAut E ≠ ⊤)
    (hn : 4 ≤ Fintype.card V) (hn5 : Fintype.card V ≠ 5) {T : Finset V}
    (hT : IsDefectSet (digraphAut E) T) : Fintype.card V ≤ 2 * #T := by
  have hTc := card_compl T
  have hTle := card_le_univ T
  by_cases h4 : 4 ≤ #Tᶜ
  · suffices 2 * #Tᶜ ≤ Fintype.card V by omega
    by_cases hedge : ∃ a ∈ Tᶜ, ∃ b ∈ Tᶜ, a ≠ b ∧ E a b
    · obtain ⟨a, ha, b, hb', hab, hE⟩ := hedge
      refine prop_digraph_indep (exists_irreflCompl_of_ne_top hirr hnt) (hb.compl hirr)
        fun x hx y hy ⟨hxy, hnotE⟩ ↦
          hnotE (edge_transfer h4 ((isDefectSet_def T).mp hT) ha hb' hx hy hab hxy hE)
    · simp only [not_exists, not_and] at hedge
      refine prop_digraph_indep (exists_edge_of_ne_top hnt) hb fun x hx y hy hxy ↦ ?_
      by_cases h : x = y
      · subst h; exact hirr x hxy
      · exact hedge x hx y hy h hxy
  · by_cases h4eq : Fintype.card V = 4 ∧ #Tᶜ = 3
    · exfalso
      rcases h4eq with ⟨hcard4, hTc3⟩
      have hT1 : #T = 1 := by omega
      obtain ⟨w, hwT⟩ := card_eq_one.mp hT1
      have hw : w ∉ Tᶜ := by simp [hwT]
      have hW : WeaklySymmetrical (digraphAut E) Tᶜ := (isDefectSet_def T).mp hT
      have htrans : ∀ x ∈ Tᶜ, ∀ y ∈ Tᶜ, E w x ↔ E w y := by
        intro x hx y hy
        by_cases hxy : x = y
        · rw [hxy]
        · have hsub : #({x, y} : Finset V) = 2 := card_pair hxy
          have hdiff : (Tᶜ \ {x, y}).Nonempty := by
            rw [← card_pos]
            have := le_card_sdiff {x, y} Tᶜ
            omega
          obtain ⟨z, hz⟩ := hdiff
          simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hz
          rcases hz with ⟨hzTc, hzx, hzy⟩
          have hg := hW.cyc3_mem hx hy hzTc hxy (Ne.symm hzx) (Ne.symm hzy)
          have hwx : w ≠ x := fun h ↦ hw (h ▸ hx)
          have hwy : w ≠ y := fun h ↦ hw (h ▸ hy)
          have hwz : w ≠ z := fun h ↦ hw (h ▸ hzTc)
          have hiff := mem_digraphAut.mp hg w x
          rw [cyc3_apply_of_ne hwx hwy hwz, cyc3_apply_left hxy (Ne.symm hzx)] at hiff
          exact hiff.symm
      obtain ⟨d, d', hd, _⟩ := hb
      obtain ⟨a, ha⟩ : Tᶜ.Nonempty := card_pos.mp (by omega)
      by_cases hwa : E w a
      · have hout3 : outDeg E w = 3 := by
          have hset : ({v | E w v} : Finset V) = Tᶜ := by
            ext v
            simp only [mem_filter, mem_univ, true_and]
            by_cases hv : v ∈ Tᶜ
            · exact iff_of_true ((htrans a ha v hv).mp hwa) hv
            · have hvw : v = w := by
                have hvT : v ∈ T := by simpa using hv
                rwa [hwT, mem_singleton] at hvT
              subst hvw
              exact iff_of_false (hirr v) hv
          rw [outDeg, hset, hTc3]
        have hd3 : d = 3 := (hd w).symm.trans hout3
        obtain ⟨u, v, huv, hnotE⟩ := exists_irreflCompl_of_ne_top hirr hnt
        have hsub : ({x | E u x} : Finset V) ⊆ univ.erase u := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          exact mem_erase.mpr ⟨fun hxu ↦ hirr u (hxu ▸ hx), mem_univ x⟩
        have hcardeq : #({x | E u x} : Finset V) = #(univ.erase u) := by
          rw [← outDeg, hd u, hd3, card_erase_of_mem (mem_univ u), card_univ, hcard4]
        have heq := eq_of_subset_of_card_le hsub hcardeq.ge
        have hvmem : v ∈ ({x | E u x} : Finset V) := by
          rw [heq]
          exact mem_erase.mpr ⟨huv.symm, mem_univ v⟩
        exact hnotE (mem_filter.mp hvmem).right
      · have hout0 : outDeg E w = 0 := by
          rw [outDeg, card_eq_zero, eq_empty_iff_forall_notMem]
          intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv
          by_cases hvTc : v ∈ Tᶜ
          · exact hwa ((htrans a ha v hvTc).mpr hv)
          · have hvw : v = w := by
              have hvT : v ∈ T := by simpa using hvTc
              rwa [hwT, mem_singleton] at hvT
            exact hirr w (hvw ▸ hv)
        have hd0 : d = 0 := (hd w).symm.trans hout0
        obtain ⟨u, v, huv⟩ := exists_edge_of_ne_top hnt
        have hpos : 0 < outDeg E u := card_pos.mpr ⟨v, by simpa using huv⟩
        have hdu : outDeg E u = d := hd u
        omega
    · omega

/-! ### The counterexample for `n = 5` -/

/-- The directed triangle `0 → 1 → 2 → 0` together with the directed 2-cycle `3 ⇄ 4`.
Exposed for evaluation by `decide`. -/
@[expose] def cexE (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

instance : DecidableRel cexE := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)))

/-- **Corollary `cor:reg-defect` as stated is false for `n = 5`.** The digraph `cexE` on 5
vertices is irreflexive, biregular (all in- and out-degrees `1`) and nontrivial, but
`T = {3, 4}` has `V \ T = {0, 1, 2}` weakly symmetrical (the 3-cycle `(0 1 2)` is an
automorphism), so the relative symmetry defect is at most `2/5 < 1/2`. -/
theorem cor_reg_defect_counterexample :
    (∀ v, ¬cexE v v) ∧ IsBiregular cexE ∧ digraphAut cexE ≠ ⊤ ∧ 4 ≤ Fintype.card (Fin 5) ∧
      IsDefectSet (digraphAut cexE) {3, 4} ∧
      2 * #({3, 4} : Finset (Fin 5)) < Fintype.card (Fin 5) := by
  refine ⟨by decide, ⟨1, 1, by decide, by decide⟩, fun h ↦ ?_, by simp, ?_, by decide⟩
  · have := (mem_digraphAut.mp (h ▸ Subgroup.mem_top (swap (0 : Fin 5) 1)) 0 1)
    revert this
    decide
  · have hc : ({3, 4} : Finset (Fin 5))ᶜ = {0, 1, 2} := by decide
    rw [isDefectSet_def, hc]
    refine weaklySymmetrical_of_cyc3_mem (by decide) (by decide) (by decide) ?_
    rw [mem_digraphAut]
    decide

end Papers.arxiv_1512_03547
