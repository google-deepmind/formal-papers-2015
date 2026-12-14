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

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Section 2.4: Twins and Symmetrical Sets

Definitions `def:twins`, `def:symmetrical`, `def:defect` and the statements of Section 2.4
(`main.tex:1057–1236`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

For a permutation group `G ≤ Sym(Ω)`, distinct points `x, y` are *strong twins* if the
transposition `(x y)` lies in `G`, and *weak twins* if they are strong twins or some 3-cycle
`(x y z)` lies in `G`. A set `Ψ` with `|Ψ| ≥ 2` is *strongly / weakly symmetrical* if all pairs of
its points are strong / weak twins.

## Main declarations

- `cyc3 x y z`: the 3-cycle `x ↦ y ↦ z ↦ x`.
- `StrongTwins`, `WeakTwins`, `StronglySymmetrical`, `WeaklySymmetrical`, `IsDefectSet`.
- `strongTwins_equivalence`, `weakTwins_equivalence`: the Observation after `def:twins`.
- `WeaklySymmetrical.cyc3_mem`: every 3-cycle on a weakly symmetrical set lies in `G`.
- `stronglySymmetrical_iff`, `weaklySymmetrical_iff`: Observation `obs:weak-alt`.
- `relAut`: the automorphism group of a `k`-ary relational structure.
- `prop_alt_sym`: Proposition `prop:alt-sym` (any `k + 2` pairwise weak twins of a `k`-ary
  relational structure are pairwise strong twins).
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

variable {Ω : Type*} [DecidableEq Ω]

/-! ### 3-cycles -/

/-- The 3-cycle `(x y z)`, mapping `x ↦ y ↦ z ↦ x`. Exposed so that concrete instances can be
evaluated by `decide`. -/
@[expose] def cyc3 (x y z : Ω) : Perm Ω := swap x y * swap y z

theorem cyc3_def (x y z : Ω) : cyc3 x y z = swap x y * swap y z := rfl

section cyc3

variable {x y z : Ω}

theorem cyc3_apply_left (hxy : x ≠ y) (hxz : x ≠ z) : cyc3 x y z x = y := by
  simp [cyc3, swap_apply_of_ne_of_ne hxy hxz]

theorem cyc3_apply_mid (hxz : x ≠ z) (hyz : y ≠ z) : cyc3 x y z y = z := by
  simp [cyc3, swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz)]

theorem cyc3_apply_right : cyc3 x y z z = x := by
  simp [cyc3]

theorem cyc3_apply_of_ne {w : Ω} (hx : w ≠ x) (hy : w ≠ y) (hz : w ≠ z) : cyc3 x y z w = w := by
  simp [cyc3, swap_apply_of_ne_of_ne hy hz, swap_apply_of_ne_of_ne hx hy]

/-- Conjugating a 3-cycle relabels its points. -/
theorem mul_cyc3_mul_inv (g : Perm Ω) (x y z : Ω) :
    g * cyc3 x y z * g⁻¹ = cyc3 (g x) (g y) (g z) := by
  simp only [cyc3, swap_apply_apply, mul_assoc, inv_mul_cancel_left]

theorem cyc3_rotate (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : cyc3 y z x = cyc3 x y z := by
  ext w
  simp only [cyc3, Perm.mul_apply, swap_apply_def]
  grind

theorem cyc3_inv (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : (cyc3 x y z)⁻¹ = cyc3 y x z := by
  rw [inv_eq_iff_eq_inv]
  ext w
  simp only [cyc3, Perm.mul_apply, mul_inv_rev, swap_inv, swap_apply_def]
  grind

/-- `cyc3 x y z` is a 3-cycle (for distinct `x, y, z`). -/
theorem isThreeCycle_cyc3 [Fintype Ω] (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (cyc3 x y z).IsThreeCycle := by
  rw [cyc3, swap_comm x y]
  exact isThreeCycle_swap_mul_swap_same hxy.symm hyz hxz

end cyc3

/-! ### Twins -/

/-- `x` and `y` are *strong twins* for `G` if `x ≠ y` and the transposition `(x y)` is in `G`
(Definition `def:twins`). -/
def StrongTwins (G : Subgroup (Perm Ω)) (x y : Ω) : Prop := x ≠ y ∧ swap x y ∈ G

/-- `x` and `y` are *weak twins* for `G` if `x ≠ y` and either `(x y) ∈ G` or some 3-cycle
`(x y z)` with `z ∉ {x, y}` is in `G` (Definition `def:twins`). -/
def WeakTwins (G : Subgroup (Perm Ω)) (x y : Ω) : Prop :=
  x ≠ y ∧ (swap x y ∈ G ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ cyc3 x y z ∈ G)

variable {G : Subgroup (Perm Ω)}

theorem strongTwins_iff {x y : Ω} : StrongTwins G x y ↔ x ≠ y ∧ swap x y ∈ G := Iff.rfl

theorem weakTwins_iff {x y : Ω} :
    WeakTwins G x y ↔ x ≠ y ∧ (swap x y ∈ G ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ cyc3 x y z ∈ G) := Iff.rfl

theorem StrongTwins.weakTwins {x y : Ω} (h : StrongTwins G x y) : WeakTwins G x y := by
  obtain ⟨hxy, hs⟩ := h
  exact ⟨hxy, Or.inl hs⟩

theorem StrongTwins.symm {x y : Ω} (h : StrongTwins G x y) : StrongTwins G y x := by
  obtain ⟨hxy, hs⟩ := h
  exact ⟨hxy.symm, by rwa [swap_comm]⟩

section memLemmas

variable {x y z : Ω}

theorem cyc3_mem_rotate (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : cyc3 x y z ∈ G) :
    cyc3 y z x ∈ G := by
  rwa [cyc3_rotate hxy hxz hyz]

theorem cyc3_mem_swap (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : cyc3 x y z ∈ G) :
    cyc3 y x z ∈ G := by
  rw [← cyc3_inv hxy hxz hyz]; exact G.inv_mem h

theorem cyc3_mem_conj {g : Perm Ω} (hg : g ∈ G) (h : cyc3 x y z ∈ G) :
    cyc3 (g x) (g y) (g z) ∈ G := by
  rw [← mul_cyc3_mul_inv]; exact G.mul_mem (G.mul_mem hg h) (G.inv_mem hg)

theorem weakTwins_of_cyc3_mem (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : cyc3 x y z ∈ G) :
    WeakTwins G x y :=
  ⟨hxy, Or.inr ⟨z, hxz.symm, hyz.symm, h⟩⟩

end memLemmas

theorem WeakTwins.symm {x y : Ω} (h : WeakTwins G x y) : WeakTwins G y x := by
  obtain ⟨hxy, hs | ⟨z, hzx, hzy, hz⟩⟩ := h
  · exact ⟨hxy.symm, Or.inl (by rwa [swap_comm])⟩
  · exact weakTwins_of_cyc3_mem hxy.symm hzy.symm hzx.symm
      (cyc3_mem_swap hxy hzx.symm hzy.symm hz)

/-- A weak-twin witness for `(x, y)` that fixes a third point `w` while moving `x` to `y`. -/
theorem WeakTwins.exists_mem_apply {x y w : Ω} (h : WeakTwins G x y) (hwx : w ≠ x)
    (hwy : w ≠ y) :
    cyc3 x y w ∈ G ∨ ∃ g ∈ G, g x = y ∧ g w = w ∧ g y ≠ y ∧ g y ≠ w := by
  obtain ⟨hxy, hs | ⟨z, hzx, hzy, hz⟩⟩ := h
  · exact Or.inr ⟨_, hs, swap_apply_left _ _, swap_apply_of_ne_of_ne hwx hwy,
      by simp [hxy], by simp [hwx.symm]⟩
  · by_cases hzw : z = w
    · exact Or.inl (hzw ▸ hz)
    · exact Or.inr ⟨_, hz, cyc3_apply_left hxy hzx.symm,
        cyc3_apply_of_ne hwx hwy (Ne.symm hzw), by rw [cyc3_apply_mid hzx.symm hzy.symm]; exact hzy,
        by rw [cyc3_apply_mid hzx.symm hzy.symm]; exact hzw⟩

/-- **Observation after `def:twins`.** "Strong twin or equal" is an equivalence relation. -/
theorem strongTwins_equivalence : Equivalence (fun x y : Ω ↦ x = y ∨ StrongTwins G x y) where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm
  trans := by
    rintro x y z (rfl | hxy) (rfl | hyz)
    · exact Or.inl rfl
    · exact Or.inr hyz
    · exact Or.inr hxy
    · by_cases hxz : x = z
      · exact Or.inl hxz
      obtain ⟨hxy_ne, hxy_mem⟩ := hxy
      obtain ⟨-, hyz_mem⟩ := hyz
      refine Or.inr ⟨hxz, ?_⟩
      have := G.mul_mem (G.mul_mem hyz_mem hxy_mem) hyz_mem
      rwa [swap_mul_swap_mul_swap hxy_ne hxz, swap_comm] at this

/-- **Observation after `def:twins`.** "Weak twin or equal" is an equivalence relation. -/
theorem weakTwins_equivalence : Equivalence (fun x y : Ω ↦ x = y ∨ WeakTwins G x y) where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm
  trans := by
    rintro x y z (rfl | hxy) (rfl | hyz)
    · exact Or.inl rfl
    · exact Or.inr hyz
    · exact Or.inr hxy
    · by_cases hxz : x = z
      · exact Or.inl hxz
      refine Or.inr ?_
      have hxy_ne : x ≠ y := hxy.left
      have hyz_ne : y ≠ z := hyz.left
      -- move `y` to `z` by an element of `G` fixing `x`, then conjugate the `(x, y)` witness
      rcases hyz.exists_mem_apply (w := x) hxy_ne hxz with h | ⟨g, hg, hgy, hgx, -, -⟩
      · -- `(y z x) ∈ G`, i.e. `(x y z) ∈ G`, so `(x z y) = (x y z)⁻¹ ∈ G`
        rw [cyc3_rotate hxy_ne hxz hyz_ne] at h
        have h2 := cyc3_mem_swap hxy_ne hxz hyz_ne h
        rw [← cyc3_rotate hxy_ne.symm hyz_ne hxz] at h2
        exact weakTwins_of_cyc3_mem hxz hxy_ne hyz_ne.symm h2
      · obtain ⟨-, hs | ⟨u, hux, huy, hu⟩⟩ := hxy
        · refine ⟨hxz, Or.inl ?_⟩
          have := G.mul_mem (G.mul_mem hg hs) (G.inv_mem hg)
          rwa [← swap_apply_apply, hgx, hgy] at this
        · refine ⟨hxz, Or.inr ⟨g u, ?_, ?_, ?_⟩⟩
          · rw [← hgx]; exact fun h ↦ hux (g.injective h)
          · rw [← hgy]; exact fun h ↦ huy (g.injective h)
          · have := cyc3_mem_conj hg hu
            rwa [hgx, hgy] at this

/-! ### Symmetrical sets -/

/-- `Ψ` is *strongly symmetrical* for `G` if `|Ψ| ≥ 2` and all pairs of distinct points of `Ψ`
are strong twins (Definition `def:symmetrical`). -/
def StronglySymmetrical (G : Subgroup (Perm Ω)) (Ψ : Finset Ω) : Prop :=
  2 ≤ #Ψ ∧ ∀ x ∈ Ψ, ∀ y ∈ Ψ, x ≠ y → StrongTwins G x y

/-- `Ψ` is *weakly symmetrical* for `G` if `|Ψ| ≥ 2` and all pairs of distinct points of `Ψ`
are weak twins (Definition `def:symmetrical`). -/
def WeaklySymmetrical (G : Subgroup (Perm Ω)) (Ψ : Finset Ω) : Prop :=
  2 ≤ #Ψ ∧ ∀ x ∈ Ψ, ∀ y ∈ Ψ, x ≠ y → WeakTwins G x y

/-- `T` is admissible in the definition of the symmetry defect (Definition `def:defect`):
`Ω \ T` is weakly symmetrical. The *symmetry defect* of `G` is the least `|T|` over such `T`;
we state lower bounds on it as bounds on `|T|` for every admissible `T`. -/
def IsDefectSet [Fintype Ω] (G : Subgroup (Perm Ω)) (T : Finset Ω) : Prop :=
  WeaklySymmetrical G Tᶜ

/-- `Sym(Ψ)`, viewed as a subgroup of `Sym(Ω)` fixing `Ω \ Ψ` pointwise. -/
def symOn (Ψ : Finset Ω) : Subgroup (Perm Ω) := (Perm.ofSubtype : Perm Ψ →* Perm Ω).range

/-- `Alt(Ψ)`, viewed as a subgroup of `Sym(Ω)` fixing `Ω \ Ψ` pointwise. -/
def altOn (Ψ : Finset Ω) : Subgroup (Perm Ω) :=
  (alternatingGroup Ψ).map (Perm.ofSubtype : Perm Ψ →* Perm Ω)

theorem stronglySymmetrical_def (Ψ : Finset Ω) :
    StronglySymmetrical G Ψ ↔ 2 ≤ #Ψ ∧ ∀ x ∈ Ψ, ∀ y ∈ Ψ, x ≠ y → StrongTwins G x y := Iff.rfl

theorem weaklySymmetrical_def (Ψ : Finset Ω) :
    WeaklySymmetrical G Ψ ↔ 2 ≤ #Ψ ∧ ∀ x ∈ Ψ, ∀ y ∈ Ψ, x ≠ y → WeakTwins G x y := Iff.rfl

theorem isDefectSet_def [Fintype Ω] (T : Finset Ω) : IsDefectSet G T ↔ WeaklySymmetrical G Tᶜ :=
  Iff.rfl

/-- Replacing the third point of a 3-cycle in `G` by a weak twin of it. -/
theorem cyc3_mem_replace {a b c d : Ω} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a)
    (hdb : d ≠ b) (hdc : d ≠ c) (h : cyc3 a b c ∈ G) (hcd : WeakTwins G c d) :
    cyc3 a b d ∈ G := by
  obtain ⟨-, hs | ⟨e, hec, hed, he⟩⟩ := hcd
  · have := cyc3_mem_conj hs h
    rwa [swap_apply_of_ne_of_ne hac hda.symm, swap_apply_of_ne_of_ne hbc hdb.symm,
      swap_apply_left] at this
  · by_cases hea : e = a
    · subst hea
      have hi := G.inv_mem he
      rw [cyc3_inv hdc.symm hac.symm hda] at hi
      have := cyc3_mem_conj hi h
      rw [cyc3_apply_right, cyc3_apply_of_ne hdb.symm hbc hab.symm,
        cyc3_apply_mid hda hac.symm] at this
      have h2 := cyc3_mem_swap hdb hda hab.symm this
      rwa [cyc3_rotate hab hda.symm hdb.symm] at h2
    · by_cases heb : e = b
      · subst heb
        have hi := G.inv_mem he
        rw [cyc3_inv hdc.symm hbc.symm hdb] at hi
        have := cyc3_mem_conj hi h
        rw [cyc3_apply_of_ne hda.symm hac hab, cyc3_apply_right,
          cyc3_apply_mid hdb hbc.symm] at this
        have h2 := cyc3_mem_swap hda.symm hab hdb this
        rwa [← cyc3_rotate hda hdb hab] at h2
      · have := cyc3_mem_conj he h
        rwa [cyc3_apply_of_ne hac hda.symm (Ne.symm hea),
          cyc3_apply_of_ne hbc hdb.symm (Ne.symm heb),
          cyc3_apply_left hdc.symm hec.symm] at this

/-- On a weakly symmetrical set, every pair of distinct points that are weak twins and every
third point give a 3-cycle in `G`. -/
theorem cyc3_mem_of_weakTwins {a b d : Ω} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (h1 : WeakTwins G a b) (h2 : WeakTwins G b d) (h3 : WeakTwins G a d) : cyc3 a b d ∈ G := by
  obtain ⟨-, hs | ⟨u, hua, hub, hu⟩⟩ := h1
  · obtain ⟨-, hs' | ⟨e, heb, hed, he⟩⟩ := h2
    · exact G.mul_mem hs hs'
    · by_cases hea : e = a
      · subst hea
        rwa [cyc3_rotate hab had hbd] at he
      · have h4 := cyc3_mem_conj hs he
        rw [swap_apply_right, swap_apply_of_ne_of_ne had.symm hbd.symm,
          swap_apply_of_ne_of_ne hea heb] at h4
        have he' : cyc3 e b d ∈ G := by
          rwa [cyc3_rotate hed.symm hbd.symm heb, cyc3_rotate hbd heb.symm hed.symm]
        have h5 := cyc3_mem_replace had (Ne.symm hea) hed.symm hab.symm hbd heb.symm h4
          (weakTwins_of_cyc3_mem heb hed hbd he')
        have h6 := cyc3_mem_swap had hab hbd.symm h5
        rwa [← cyc3_rotate had.symm hbd.symm hab] at h6
  · by_cases hud : u = d
    · exact hud ▸ hu
    have r1 : cyc3 b u a ∈ G := by rwa [cyc3_rotate hab hua.symm hub.symm]
    have r2 := cyc3_mem_replace hub.symm hab.symm hua (Ne.symm hbd) (Ne.symm hud) had.symm
      r1 h3
    have r3 : cyc3 d b u ∈ G := by rwa [← cyc3_rotate hbd.symm (Ne.symm hud) hub.symm]
    have hu' : cyc3 u a b ∈ G := by
      rwa [cyc3_rotate hub.symm hab.symm hua, cyc3_rotate hab hua.symm hub.symm]
    have r5 := cyc3_mem_replace hbd.symm (Ne.symm hud) hub.symm had hab hua.symm r3
      (weakTwins_of_cyc3_mem hua hub hab hu')
    have r6 := cyc3_mem_swap hbd.symm had.symm hab.symm r5
    rwa [cyc3_rotate hab had hbd] at r6

/-- **Every 3-cycle on a weakly symmetrical set lies in `G`.** -/
theorem WeaklySymmetrical.cyc3_mem {Ψ : Finset Ω} (h : WeaklySymmetrical G Ψ) {a b d : Ω}
    (ha : a ∈ Ψ) (hb : b ∈ Ψ) (hd : d ∈ Ψ) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    cyc3 a b d ∈ G := by
  obtain ⟨-, hpair⟩ := h
  exact cyc3_mem_of_weakTwins hab had hbd (hpair a ha b hb hab) (hpair b hb d hd hbd)
    (hpair a ha d hd had)

theorem ofSubtype_cyc3 {Ψ : Finset Ω} (a b c : Ψ) :
    Perm.ofSubtype (cyc3 a b c) = cyc3 (a : Ω) b c := by
  simp [cyc3, ofSubtype_swap_eq]

/-- `Perm.ofSubtype σ` belongs to `symOn Ψ`. -/
theorem ofSubtype_mem_symOn {Ψ : Finset Ω} (σ : Perm Ψ) : Perm.ofSubtype σ ∈ symOn Ψ :=
  ⟨σ, rfl⟩

/-- `Sym(Ψ) ≤ G` iff all transpositions of points of `Ψ` lie in `G`. -/
theorem symOn_le_iff {Ψ : Finset Ω} :
    symOn Ψ ≤ G ↔ ∀ x ∈ Ψ, ∀ y ∈ Ψ, x ≠ y → swap x y ∈ G := by
  constructor
  · intro h x hx y hy hxy
    apply h
    refine ⟨swap ⟨x, hx⟩ ⟨y, hy⟩, ?_⟩
    simp [ofSubtype_swap_eq]
  · intro h
    rw [symOn, MonoidHom.range_eq_map, ← closure_isSwap, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨σ, ⟨x, y, hxy, rfl⟩, rfl⟩
    rw [ofSubtype_swap_eq]
    exact h x x.prop y y.prop (fun e ↦ hxy (Subtype.ext e))

/-- `Alt(Ψ) ≤ G` iff all 3-cycles on points of `Ψ` lie in `G`. -/
theorem altOn_le_iff {Ψ : Finset Ω} :
    altOn Ψ ≤ G ↔ ∀ a ∈ Ψ, ∀ b ∈ Ψ, ∀ c ∈ Ψ, a ≠ b → a ≠ c → b ≠ c → cyc3 a b c ∈ G := by
  constructor
  · intro h a ha b hb c hc hab hac hbc
    apply h
    have hne : ∀ {u v : Ω} (hu : u ∈ Ψ) (hv : v ∈ Ψ), u ≠ v →
        (⟨u, hu⟩ : Ψ) ≠ ⟨v, hv⟩ := fun _ _ h e ↦ h (congrArg Subtype.val e)
    refine ⟨cyc3 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩, ?_, ofSubtype_cyc3 _ _ _⟩
    exact (isThreeCycle_cyc3 (hne ha hb hab) (hne ha hc hac) (hne hb hc hbc)).mem_alternatingGroup
  · intro h
    rw [altOn, ← closure_three_cycles_eq_alternating, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨a, ha⟩ : σ.support.Nonempty := by
      rw [← Finset.card_pos, hσ.card_support]; norm_num
    have hnd := hσ.nodup_iff_mem_support.mpr ha
    have heq := hσ.eq_swap_mul_swap_iff_mem_support.mpr ha
    rw [heq, ← cyc3_def, ofSubtype_cyc3]
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h1, h2⟩, h3⟩
    exact h _ a.prop _ (σ a).prop _ (σ (σ a)).prop (fun e ↦ h1 (Subtype.ext e))
      (fun e ↦ h2 (Subtype.ext e)) (fun e ↦ h3 (Subtype.ext e))

/-- **Observation `obs:weak-alt`, strong part.** `Ψ` is strongly symmetrical iff `|Ψ| ≥ 2` and
`Sym(Ψ) ≤ G`. -/
theorem stronglySymmetrical_iff {Ψ : Finset Ω} :
    StronglySymmetrical G Ψ ↔ 2 ≤ #Ψ ∧ symOn Ψ ≤ G := by
  rw [symOn_le_iff]
  exact and_congr_right fun _ ↦ ⟨fun h x hx y hy hxy ↦ (h x hx y hy hxy).right,
    fun h x hx y hy hxy ↦ ⟨hxy, h x hx y hy hxy⟩⟩

/-- A 3-cycle in `G` makes its support weakly symmetrical. -/
theorem weaklySymmetrical_of_cyc3_mem {a b c : Ω} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : cyc3 a b c ∈ G) : WeaklySymmetrical G {a, b, c} := by
  have h1 := cyc3_mem_rotate hab hac hbc h
  have h2 := cyc3_mem_rotate hbc hab.symm hac.symm h1
  have w1 := weakTwins_of_cyc3_mem hab hac hbc h
  have w2 := weakTwins_of_cyc3_mem hbc hab.symm hac.symm h1
  have w3 := weakTwins_of_cyc3_mem hac.symm hbc.symm hab h2
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]; omega
  · simp only [mem_insert, mem_singleton]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first | exact absurd rfl hxy | assumption | exact WeakTwins.symm (by assumption)

/-- On at least 3 points, weakly symmetrical iff `Alt(Ψ) ≤ G`. -/
theorem weaklySymmetrical_iff_altOn_le {Ψ : Finset Ω} (hΨ : 3 ≤ #Ψ) :
    WeaklySymmetrical G Ψ ↔ altOn Ψ ≤ G := by
  rw [altOn_le_iff]
  refine ⟨fun h a ha b hb c hc ↦ h.cyc3_mem ha hb hc, fun h ↦ ⟨by omega, ?_⟩⟩
  intro x hx y hy hxy
  obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ Ψ, z ≠ x ∧ z ≠ y := by
    by_contra! hc
    have : Ψ ⊆ {x, y} := fun z hz ↦ by
      by_cases h' : z = x
      · simp [h']
      · simp [hc z hz h']
    have := card_le_card this
    have := card_le_two (a := x) (b := y)
    omega
  exact weakTwins_of_cyc3_mem hxy hzx.symm hzy.symm (h x hx y hy z hz hxy hzx.symm hzy.symm)

/-- **Observation `obs:weak-alt`, weak part.** `Ψ` is weakly symmetrical iff either `|Ψ| ≥ 3`
and `Alt(Ψ) ≤ G`, or `|Ψ| = 2` and `Sym(Ψ) ≤ G`, or `|Ψ| = 2` and `Alt(Ψ') ≤ G` for some proper
superset `Ψ' ⊃ Ψ`. -/
theorem weaklySymmetrical_iff {Ψ : Finset Ω} :
    WeaklySymmetrical G Ψ ↔ (3 ≤ #Ψ ∧ altOn Ψ ≤ G) ∨ (#Ψ = 2 ∧ symOn Ψ ≤ G) ∨
      (#Ψ = 2 ∧ ∃ Ψ', Ψ ⊂ Ψ' ∧ altOn Ψ' ≤ G) := by
  constructor
  · intro h
    have ⟨hcard, hpair⟩ := h
    rcases (show 3 ≤ #Ψ ∨ #Ψ = 2 by omega) with h3 | h2
    · exact Or.inl ⟨h3, (weaklySymmetrical_iff_altOn_le h3).mp h⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h2
    obtain ⟨-, hs | ⟨z, hzx, hzy, hz⟩⟩ := hpair x (by simp) y (by simp) hxy
    · refine Or.inr (Or.inl ⟨h2, symOn_le_iff.mpr ?_⟩)
      simp only [mem_insert, mem_singleton]
      rintro a (rfl | rfl) b (rfl | rfl) hab
      · exact absurd rfl hab
      · exact hs
      · rwa [swap_comm]
      · exact absurd rfl hab
    · have hW := weaklySymmetrical_of_cyc3_mem hxy hzx.symm hzy.symm hz
      have h3 : 3 ≤ #({x, y, z} : Finset Ω) := by
        rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm]
      refine Or.inr (Or.inr ⟨h2, {x, y, z}, ?_, (weaklySymmetrical_iff_altOn_le h3).mp hW⟩)
      refine ssubset_iff_of_subset
        (by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto)
        |>.mpr ⟨z, by simp, ?_⟩
      simp [hzx, hzy]
  · rintro (⟨h3, h⟩ | ⟨h2, h⟩ | ⟨h2, Ψ', hss, h⟩)
    · exact (weaklySymmetrical_iff_altOn_le h3).mpr h
    · exact ⟨h2.ge, fun x hx y hy hxy ↦ ⟨hxy, Or.inl (symOn_le_iff.mp h x hx y hy hxy)⟩⟩
    · have h3 : 3 ≤ #Ψ' := by have := card_lt_card hss; omega
      have hW := (weaklySymmetrical_iff_altOn_le h3).mpr h
      exact ⟨h2.ge, fun x hx y hy hxy ↦ hW.right x (hss.subset hx) y (hss.subset hy) hxy⟩

/-! ### Relational structures and Proposition `prop:alt-sym` -/

/-- The automorphism group of the `k`-ary relational structure `(Ω; R_i)_{i ∈ ι}`: the
permutations `σ` with `R_i^σ = R_i` for all `i`. -/
def relAut {ι : Type*} {k : ℕ} (R : ι → Set (Fin k → Ω)) : Subgroup (Perm Ω) where
  carrier := {σ | ∀ i (v : Fin k → Ω), σ ∘ v ∈ R i ↔ v ∈ R i}
  one_mem' _ _ := by simp
  mul_mem' {σ τ} hσ hτ i v := by
    simp only [Set.mem_ofPred_eq] at hσ hτ
    rw [Perm.coe_mul, Function.comp_assoc, hσ, hτ]
  inv_mem' {σ} hσ i v := by
    simp only [Set.mem_ofPred_eq] at hσ
    rw [← hσ i, ← Function.comp_assoc, ← Perm.coe_mul, mul_inv_cancel, Perm.coe_one,
      Function.id_comp]

omit [DecidableEq Ω] in
theorem mem_relAut {ι : Type*} {k : ℕ} {R : ι → Set (Fin k → Ω)} {σ : Perm Ω} :
    σ ∈ relAut R ↔ ∀ i (v : Fin k → Ω), σ ∘ v ∈ R i ↔ v ∈ R i := Iff.rfl

/-- On a weakly symmetrical set `Ψ` of size at least `k + 2`, for any distinct `x, y ∈ Ψ` and any
`k`-tuple `v`, some element of `G` acts on the entries of `v` as the transposition `(x y)` does. -/
theorem WeaklySymmetrical.exists_mem_comp_eq_swap_comp {k : ℕ} {Ψ : Finset Ω}
    (h : WeaklySymmetrical G Ψ) (hΨ : k + 2 ≤ #Ψ) {x y : Ω} (hx : x ∈ Ψ) (hy : y ∈ Ψ)
    (hxy : x ≠ y) (v : Fin k → Ω) :
    ∃ g ∈ G, g ∘ v = swap x y ∘ v := by
  set S : Finset Ω := univ.image v
  have hS : #S ≤ k := card_image_le.trans (by simp)
  have hfree : 2 ≤ #(Ψ \ S) := by
    have := le_card_sdiff S Ψ; omega
  have hyS2 : ∀ {a b : Ω}, a ∉ S → b ∉ S → (swap a b) ∘ v = v := fun ha hb ↦ by
    funext i
    exact swap_apply_of_ne_of_ne (fun e ↦ ha (e ▸ mem_image_of_mem v (mem_univ i)))
      (fun e ↦ hb (e ▸ mem_image_of_mem v (mem_univ i)))
  have hpick : ∀ w : Ω, ∃ u ∈ Ψ \ S, u ≠ w := by
    intro w
    by_contra! hc
    have : Ψ \ S ⊆ {w} := fun u hu ↦ mem_singleton.mpr (hc u hu)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · obtain ⟨u, hu, -⟩ := hpick x
    obtain ⟨w, hw, hwu⟩ := hpick u
    obtain ⟨huΨ, huS⟩ := mem_sdiff.mp hu
    obtain ⟨hwΨ, hwS⟩ := mem_sdiff.mp hw
    have hux : u ≠ x := fun e ↦ huS (e ▸ hxS)
    have huy : u ≠ y := fun e ↦ huS (e ▸ hyS)
    have hwx : w ≠ x := fun e ↦ hwS (e ▸ hxS)
    have hwy : w ≠ y := fun e ↦ hwS (e ▸ hyS)
    refine ⟨cyc3 x y u * cyc3 y u w, G.mul_mem ?_ ?_, ?_⟩
    · exact h.cyc3_mem hx hy huΨ hxy hux.symm huy.symm
    · exact h.cyc3_mem hy huΨ hwΨ huy.symm hwy.symm hwu.symm
    · rw [cyc3_def, cyc3_def, mul_assoc, ← mul_assoc (swap y u), swap_mul_self, one_mul,
        Perm.coe_mul, Function.comp_assoc, hyS2 huS hwS]
  · obtain ⟨u, hu, huy⟩ := hpick y
    obtain ⟨huΨ, huS⟩ := mem_sdiff.mp hu
    have hux : u ≠ x := fun e ↦ huS (e ▸ hxS)
    refine ⟨cyc3 x y u, h.cyc3_mem hx hy huΨ hxy hux.symm huy.symm, ?_⟩
    rw [cyc3_def, Perm.coe_mul, Function.comp_assoc, hyS2 hyS huS]
  · obtain ⟨u, hu, hux⟩ := hpick x
    obtain ⟨huΨ, huS⟩ := mem_sdiff.mp hu
    have huy : u ≠ y := fun e ↦ huS (e ▸ hyS)
    refine ⟨cyc3 y x u, h.cyc3_mem hy hx huΨ hxy.symm huy.symm hux.symm, ?_⟩
    rw [cyc3_def, swap_comm, Perm.coe_mul, Function.comp_assoc, hyS2 hxS huS]
  · exact ⟨1, G.one_mem, by rw [hyS2 hxS hyS]; rfl⟩

/-- **Proposition `prop:alt-sym`.** Let `X` be a `k`-ary relational structure on `Ω` and
`Ψ ⊆ Ω` with `|Ψ| ≥ k + 2`. If `Ψ` is weakly symmetrical for `Aut(X)`, then it is strongly
symmetrical. -/
theorem prop_alt_sym {ι : Type*} {k : ℕ} (R : ι → Set (Fin k → Ω)) {Ψ : Finset Ω}
    (hΨ : k + 2 ≤ #Ψ) (h : WeaklySymmetrical (relAut R) Ψ) :
    StronglySymmetrical (relAut R) Ψ := by
  refine ⟨h.left, fun x hx y hy hxy ↦ ⟨hxy, ?_⟩⟩
  intro i v
  constructor
  · intro hv
    obtain ⟨g, hg, hgv⟩ := h.exists_mem_comp_eq_swap_comp hΨ hx hy hxy (swap x y ∘ v)
    have hss : ⇑(swap x y) ∘ ⇑(swap x y) ∘ v = v := by funext j; simp
    rw [hss] at hgv
    rw [← hgv]; exact (hg i _).mpr hv
  · intro hv
    obtain ⟨g, hg, hgv⟩ := h.exists_mem_comp_eq_swap_comp hΨ hx hy hxy v
    rw [← hgv]; exact (hg i v).mpr hv

end Papers.arxiv_1512_03547
