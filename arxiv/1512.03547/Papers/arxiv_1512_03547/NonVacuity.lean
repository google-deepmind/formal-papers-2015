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

public import Papers.arxiv_1512_03547.CoherentConfig
public import Papers.arxiv_1512_03547.DesignLemma
public import Papers.arxiv_1512_03547.Digraph
public import Papers.arxiv_1512_03547.Hypergraph
public import Papers.arxiv_1512_03547.JohnsonResilience
public import Papers.arxiv_1512_03547.LocalCertificates
public import Papers.arxiv_1512_03547.MasterAlgorithm
public import Papers.arxiv_1512_03547.Quotients
public import Papers.arxiv_1512_03547.SplitOrJohnson
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Non-Vacuity Witnesses

The joint hypotheses of the headline theorems with custom predicates are satisfiable by
non-degenerate examples:

- `prop_alt_sym_hyps`: a unary structure on 4 points (`k = 1`) whose automorphism group is
  `Sym{1, 2, 3}`; `Ψ = {1, 2, 3}` has `|Ψ| = k + 2` and is weakly symmetrical.
- `cor_reg_defect_hyps`: the perfect matching `u ↔ u + 3` on 6 vertices is nontrivial,
  irreflexive and biregular, and `T = {1, 2, 4, 5}` is a defect set (`{0, 3}` is symmetrical).
- `prop_digraph_indep_hyps`: the counterexample digraph `cexE` is nonempty and biregular, with
  the independent set `{0, 3}`.
- `prop_weak_is_strong_hyps`: in the nontrivial single-edge hypergraph `{{0, 1, 2}}` on `Fin 4`,
  `0` and `1` are weak twins via the 3-cycle `(0 1 2)`.
- `prop_proportion_hyps`: the hypergraph `{V}` on 2 points is nonempty, regular and 2-uniform.
- `lem_topfactor_hyps`: `G = S = A₅` (simple and nonabelian), with the trivial subdirect
  decomposition.
- `cor_affected_hyps`: `G = Sym(Fin 5)` acting on `Fin 5` via the identity homomorphism; `φ` is a
  giant representation and `0` is affected.
- `classicalCC_hyps`: the directed 3-cycle coherent configuration on `Fin 3`, where `0` and `1`
  are weak but not strong twins.
- `prop_semiregular_defect_hyps`: the semiregular bipartite graph on `Fin 4 × Fin 2` with
  `E x y ↔ x.val % 2 = y.val`, where `{1, 3}` is a defect set.
- `uniprimitive_hyps`: the directed 3-cycle `directedC3CC` is uniprimitive (`IsUniprimitive`).
- `johnsonScheme_hyps`: `powersetCard 2 (univ : Finset (Fin 5))` witnesses `IsJohnsonSchemeOn`
  for `J(5, 2)`.
- `fullnessCert_hyps`: `G = Perm (Fin 9)` acting on `Fin 10` fixing `9`, with the non-constant
  `Bool`-valued string `i ↦ decide (i.val < 9)`, certifies fullness of `{i | i.val < 9}`.
- `quasipoly_hyps`: the non-constant function `n ↦ n` is quasipolynomially bounded.
- `kDimWLSystem_hyps`: the strict linear order `v 0 < v 1` on `Fin 4` (`k = 2`) with the discrete
  2-skeleton `discreteCC` instantiates `KDimWLSystem 2 strictOrderRel` and satisfies the joint
  hypotheses of `thm_design` at `α = 3 / 4`.
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

/-- The unary relation "`= 0`" on `Fin 4`. -/
def unaryZero : Unit → Set (Fin 1 → Fin 4) := fun _ ↦ {v | v 0 = 0}

/-- **Non-vacuity of `prop_alt_sym`.** -/
theorem prop_alt_sym_hyps :
    1 + 2 ≤ #({1, 2, 3} : Finset (Fin 4)) ∧ WeaklySymmetrical (relAut unaryZero) {1, 2, 3} := by
  refine ⟨by decide, weaklySymmetrical_of_cyc3_mem (by decide) (by decide) (by decide) ?_⟩
  rw [mem_relAut]
  intro _ v
  have h0 : cyc3 (1 : Fin 4) 2 3 0 = 0 := by decide
  simp only [unaryZero, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · intro h
    rw [← h0] at h
    exact (cyc3 (1 : Fin 4) 2 3).injective h
  · intro h
    rw [h, h0]

/-- The perfect matching `u ↔ u + 3` on `Fin 6`. -/
def matchE (u v : Fin 6) : Prop := v = u + 3

instance : DecidableRel matchE := fun u v ↦ inferInstanceAs (Decidable (v = u + 3))

/-- **Non-vacuity of `cor_reg_defect`.** -/
theorem cor_reg_defect_hyps :
    (∀ v, ¬matchE v v) ∧ IsBiregular matchE ∧ digraphAut matchE ≠ ⊤ ∧
      4 ≤ Fintype.card (Fin 6) ∧ Fintype.card (Fin 6) ≠ 5 ∧
      IsDefectSet (digraphAut matchE) {1, 2, 4, 5} := by
  have hswap : swap (0 : Fin 6) 3 ∈ digraphAut matchE := by
    rw [mem_digraphAut]; decide
  refine ⟨by decide, isBiregular_iff.mpr ⟨1, 1, by decide, by decide⟩, fun h ↦ ?_, by decide,
    by decide, ?_⟩
  · have := mem_digraphAut.mp (h ▸ Subgroup.mem_top (swap (0 : Fin 6) 1)) 0 3
    revert this
    decide
  · have hc : ({1, 2, 4, 5} : Finset (Fin 6))ᶜ = {0, 3} := by decide
    rw [isDefectSet_def, hc, weaklySymmetrical_def]
    refine ⟨by decide, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact (strongTwins_iff.mpr ⟨by decide, hswap⟩).weakTwins
    · exact (strongTwins_iff.mpr ⟨by decide, by rw [swap_comm]; exact hswap⟩).weakTwins
    · exact absurd rfl hxy

/-- **Non-vacuity of `prop_digraph_indep`.** -/
theorem prop_digraph_indep_hyps :
    (∃ u v, cexE u v) ∧ IsBiregular cexE ∧ IsIndependent cexE {0, 3} :=
  ⟨⟨0, 1, by decide⟩, isBiregular_iff.mpr ⟨1, 1, by decide, by decide⟩,
    isIndependent_iff.mpr (by decide)⟩

/-- The nontrivial single-edge hypergraph `{{0, 1, 2}}` on `Fin 4`. -/
@[expose] def singleEdgeHyp : Finset (Finset (Fin 4)) := {{0, 1, 2}}

/-- **Non-vacuity of `prop_weak_is_strong`.** -/
theorem prop_weak_is_strong_hyps :
    singleEdgeHyp.Nonempty ∧ hypAut singleEdgeHyp ≠ ⊤ ∧
      WeakTwins (hypAut singleEdgeHyp) 0 1 := by
  refine ⟨by decide, fun h ↦ ?_,
    weakTwins_iff.mpr ⟨by decide, Or.inr ⟨2, by decide, by decide, ?_⟩⟩⟩
  · have hmem := mem_hypAut.mp (h ▸ Subgroup.mem_top (swap (0 : Fin 4) 3)) {0, 1, 2}
    revert hmem
    decide
  · rw [mem_hypAut]
    intro E
    simp only [singleEdgeHyp, mem_singleton]
    constructor
    · intro hE
      have himg : ({0, 1, 2} : Finset (Fin 4)).image (cyc3 0 1 2) = {0, 1, 2} := by decide
      exact image_injective (cyc3 (0 : Fin 4) 1 2).injective (hE.trans himg.symm)
    · rintro rfl
      decide

/-- **Non-vacuity of `prop_proportion`.** -/
theorem prop_proportion_hyps :
    ({univ} : Finset (Finset (Fin 2))).Nonempty ∧
      (∀ E ∈ ({univ} : Finset (Finset (Fin 2))), #E = 2) ∧
      ∀ x : Fin 2, #{E ∈ ({univ} : Finset (Finset (Fin 2))) | x ∈ E} = 1 := by
  refine ⟨by simp, by simp, by decide⟩

/-- **Non-vacuity of `lem_topfactor`.** `A₅` is a nonabelian simple group, and it is a subdirect
product of the single factor `A₅`. -/
theorem lem_topfactor_hyps :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp), ?_⟩
  have h1 : cyc3 (0 : Fin 5) 1 2 ∈ alternatingGroup (Fin 5) :=
    (isThreeCycle_cyc3 (by decide) (by decide) (by decide)).mem_alternatingGroup
  have h2 : cyc3 (0 : Fin 5) 1 3 ∈ alternatingGroup (Fin 5) :=
    (isThreeCycle_cyc3 (by decide) (by decide) (by decide)).mem_alternatingGroup
  have hne : cyc3 (0 : Fin 5) 1 2 * cyc3 0 1 3 ≠ cyc3 0 1 3 * cyc3 0 1 2 := by decide
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- **Non-vacuity of `cor_affected`.** -/
theorem cor_affected_hyps :
    IsGiantRep (MonoidHom.id (Perm (Fin 5))) ∧
      IsAffected (MonoidHom.id (Perm (Fin 5))) (0 : Fin 5) ∧
      (1 : Fin 5) ∈ MulAction.orbit (Perm (Fin 5)) (0 : Fin 5) := by
  refine ⟨isGiantRep_iff.mpr fun σ _ ↦ ⟨σ, rfl⟩, isAffected_iff.mpr fun hle ↦ ?_,
    ⟨swap (0 : Fin 5) 1, by decide⟩⟩
  have hmem : cyc3 (0 : Fin 5) 1 2 ∈
      (MulAction.stabilizer (Perm (Fin 5)) (0 : Fin 5)).map (MonoidHom.id (Perm (Fin 5))) :=
    hle (isThreeCycle_cyc3 (by decide) (by decide) (by decide)).mem_alternatingGroup
  rcases hmem with ⟨σ, hσ, hσeq⟩
  have hfix : cyc3 (0 : Fin 5) 1 2 0 = 0 := by
    rw [← hσeq]
    exact MulAction.mem_stabilizer_iff.mp hσ
  revert hfix
  decide

/-- The directed 3-cycle coherent configuration on `Fin 3` with colors `0` (diagonal),
`1` (`y = x + 1`), and `2` (`y = x + 2`). -/
@[expose] def directedC3Color (x y : Fin 3) : Fin 3 := y - x

/-- **Non-vacuity of `ClassicalCC` and `lem_wt_char`.** The directed 3-cycle on `Fin 3` forms a
classical coherent configuration. -/
def directedC3CC : ClassicalCC (Fin 3) (Fin 3) where
  color := directedC3Color
  inv i := -i
  p i j k := if i + j = k then 1 else 0
  surj i := ⟨0, i, by simp [directedC3Color]⟩
  diag_sep := by decide
  color_swap := by decide
  coherent := by decide

/-- Non-vacuity of `ClassicalCC`: `0` and `1` are weak (non-strong) twins in `directedC3CC`. -/
theorem classicalCC_hyps :
    WeakTwins directedC3CC.ccAut 0 1 ∧ ¬StrongTwins directedC3CC.ccAut 0 1 := by
  rw [directedC3CC.lem_wt_char (by decide), directedC3CC.outDeg_eq_p, directedC3CC.inDeg_eq_p,
    directedC3CC.vcolor_def]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro j h1 h2 h3
  revert j h1 h2 h3
  decide

/-- The semiregular bipartite graph on `Fin 4 × Fin 2` with `E x y ↔ x.val % 2 = y.val`. -/
@[expose] def parityBipE (x : Fin 4) (y : Fin 2) : Prop := x.val % 2 = y.val

instance : DecidableRel parityBipE := fun x y ↦ inferInstanceAs (Decidable (x.val % 2 = y.val))

/-- **Non-vacuity of `prop_semiregular_defect`.** -/
theorem prop_semiregular_defect_hyps :
    IsSemiregular parityBipE ∧ IsNontrivialBipartite parityBipE ∧
      IsDefectSet (bipAutLeft parityBipE) {1, 3} := by
  refine ⟨(isSemiregular_iff parityBipE).mpr ⟨1, 2, by decide, by decide⟩,
    (isNontrivialBipartite_iff parityBipE).mpr ⟨⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩⟩, ?_⟩
  have hc : ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} := by decide
  rw [isDefectSet_def, hc, weaklySymmetrical_def]
  refine ⟨by decide, ?_⟩
  have hswap : swap (0 : Fin 4) 2 ∈ bipAutLeft parityBipE := by
    rw [mem_bipAutLeft]
    decide
  simp only [mem_insert, mem_singleton]
  rintro x (rfl | rfl) y (rfl | rfl) hxy
  · exact absurd rfl hxy
  · exact (strongTwins_iff.mpr ⟨by decide, hswap⟩).weakTwins
  · exact (strongTwins_iff.mpr ⟨by decide, by rw [swap_comm]; exact hswap⟩).weakTwins
  · exact absurd rfl hxy

/-- **Non-vacuity of `ClassicalCC.IsUniprimitive`.** The directed 3-cycle `directedC3CC` is
homogeneous, primitive, and not a clique. -/
theorem uniprimitive_hyps : directedC3CC.IsUniprimitive := by
  rw [directedC3CC.isUniprimitive_iff, directedC3CC.isPrimitive_iff, directedC3CC.isHomogeneous_iff,
    directedC3CC.isClique_iff]
  refine ⟨⟨fun x y ↦ ?_, fun i ⟨x₀, y₀, hxy₀, hcol₀⟩ x y ↦ ?_⟩, fun ⟨_, hclq⟩ ↦ ?_⟩
  · rw [directedC3CC.vcolor_def, directedC3CC.vcolor_def]
    change directedC3Color x x = directedC3Color y y
    simp [directedC3Color]
  · have hi_ne : i ≠ 0 := by
      intro h0
      have : y₀ - x₀ = 0 := hcol₀.trans h0
      exact hxy₀ (sub_eq_zero.mp this).symm
    have hstep1 : ∀ a : Fin 3, directedC3CC.WeakReach i a (a + i) := fun a ↦
      directedC3CC.weakReach_single i (by change (a + i) - a = i; simp)
    have hstep2 : ∀ a : Fin 3, directedC3CC.WeakReach i a (a + i + i) := fun a ↦
      directedC3CC.weakReach_trans i (hstep1 a) (hstep1 (a + i))
    have hcases : ∀ a b c : Fin 3, c ≠ 0 → b = a ∨ b = a + c ∨ b = a + c + c := by decide
    rcases hcases x y i hi_ne with h | h | h
    · rw [h]; exact directedC3CC.weakReach_refl i x
    · rw [h]; exact hstep1 x
    · rw [h]; exact hstep2 x
  · have h := hclq 0 1 1 0 (by decide) (by decide)
    change directedC3Color 0 1 = directedC3Color 1 0 at h
    revert h; decide

/-- **Non-vacuity of `IsJohnsonSchemeOn`.** The 2-subsets of `Fin 5` form `J(5, 2)` with the
nontrivial symmetry group `Sym(5)^{(2)} = ⊤.map (johnsonPerm 2)` preserving Johnson adjacency. -/
theorem johnsonScheme_hyps :
    IsJohnsonSchemeOn ((⊤ : Subgroup (Perm (Fin 5))).map (johnsonPerm 2))
      (univ : Finset (powersetCard 2 (univ : Finset (Fin 5)))) 5 2 := by
  rw [isJohnsonSchemeOn_iff]
  refine ⟨by decide, by decide, fun _ _ _ ↦ by simp,
    Equiv.subtypeUnivEquiv fun _ ↦ mem_univ _, fun g hg x y ↦ ?_⟩
  rcases Subgroup.mem_map.mp hg with ⟨σ, -, rfl⟩
  simp only [Equiv.subtypeUnivEquiv_apply, johnsonPerm_apply_val]
  rw [← Finset.image_inter _ _ σ.injective, Finset.card_image_of_injective _ σ.injective]

/-- **Non-vacuity of `FullnessCert` and `thm_local_certificates` joint hypotheses.** For
`G = Sym(Fin 10)_{Γ}` acting on `Fin 10` (`k = 9 ≥ 9`, `|Ω| = 10 < 2^(9-2) = 128`) and the
non-constant `Bool` string `x i := decide (i.val < 9)`, `K = ⊤` is a fullness certificate for
`Γ = {i : Fin 10 | i.val < 9}`. -/
theorem fullnessCert_hyps :
    let x : Fin 10 → Bool := fun i ↦ decide (i.val < 9)
    let Γ : Finset (Fin 10) := univ.filter fun i : Fin 10 ↦ i.val < 9
    let G : Subgroup (Perm (Fin 10)) := fixingSubgroup (Perm (Fin 10)) ({(9 : Fin 10)} : Set _)
    9 ≤ 9 ∧ Nat.card (Fin 10) < 2 ^ (9 - 2) ∧ x 0 ≠ x 9 ∧
    FullnessCert (G := G) G.subtype x Γ ⊤ := by
  intro x Γ G
  refine ⟨le_rfl, by simp, by decide, ?_⟩
  have hmemΓ : ∀ {g : Perm (Fin 10)}, g ∈ G → ∀ i : Fin 10, g i ∈ Γ ↔ i ∈ Γ := by
    intro g hg i
    have hg9 : g 9 = 9 := hg ⟨9, Set.mem_singleton 9⟩
    simp only [Γ, mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      by_contra h
      have hi9 : i = 9 := Fin.ext (by omega)
      rw [hi9, hg9] at hi
      omega
    · intro hi
      by_contra h
      have hgi9 : g i = 9 := Fin.ext (by omega)
      have : i = 9 := g.injective (hgi9.trans hg9.symm)
      omega
  rw [fullnessCert_iff]
  refine ⟨fun g _ ↦ (mem_stringAut_iff).mpr (by
    funext i
    simp only [strAct_apply, x, Subgroup.smul_def, Perm.smul_def]
    exact decide_eq_decide.mpr (by simpa [Γ] using hmemΓ (G.inv_mem g.2) i)),
    fun g _ ↦ mem_setStab.mpr fun i ↦ (hmemΓ g.2 i).symm,
    fun σ _ ↦ ?_⟩
  let τ : Perm (Fin 10) := Perm.ofSubtype σ
  have hτ9 : τ 9 = 9 := Perm.ofSubtype_apply_of_not_mem σ (by simp [Γ])
  have hτG : τ ∈ G := by rintro ⟨y, rfl⟩; exact hτ9
  refine Subgroup.mem_map.mpr ⟨⟨⟨τ, hτG⟩, mem_setStab.mpr fun i ↦ (hmemΓ hτG i).symm⟩, trivial, ?_⟩
  ext ⟨a, ha⟩
  rw [restrictToSubset_apply]
  exact congrArg Fin.val (Perm.ofSubtype_apply_of_mem σ ha)

/-- **Non-vacuity of `IsQuasipolyBounded`.** The non-constant function `n ↦ (n : ℝ)` is
quasipolynomially bounded (with `C = 1, c = 1`). -/
theorem quasipoly_hyps : IsQuasipolyBounded (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isQuasipolyBounded_iff]
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simp [Real.exp_log hn_pos]

/-- The discrete pair coloring `(x, y)` on `Fin 4`. -/
@[expose] def discreteColor (x y : Fin 4) : Fin 4 × Fin 4 := (x, y)

/-- The discrete classical coherent configuration on `Fin 4`. -/
def discreteCC : ClassicalCC (Fin 4) (Fin 4 × Fin 4) where
  color := discreteColor
  inv p := (p.2, p.1)
  p i j k := if i.1 = k.1 ∧ i.2 = j.1 ∧ j.2 = k.2 then 1 else 0
  surj i := ⟨i.1, i.2, rfl⟩
  diag_sep x y z h := by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact h1.symm.trans h2
  color_swap _ _ := rfl
  coherent x y i j := by
    change _ = if i.1 = x ∧ i.2 = j.1 ∧ j.2 = y then 1 else 0
    split_ifs with h
    · rcases h with ⟨hx, hij, hy⟩
      have hfilt : (univ.filter fun z : Fin 4 ↦
          discreteColor x z = i ∧ discreteColor z y = j) = {i.2} := by
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_singleton, discreteColor, Prod.ext_iff]
        exact ⟨fun ⟨⟨_, hz⟩, _⟩ ↦ hz, fun hz ↦ ⟨⟨hx.symm, hz⟩, ⟨hz.trans hij, hy.symm⟩⟩⟩
      rw [hfilt, card_singleton]
    · have hfilt : (univ.filter fun z : Fin 4 ↦
          discreteColor x z = i ∧ discreteColor z y = j) = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ ⟨h1, h2⟩
        apply h
        rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
        rcases Prod.ext_iff.mp h2 with ⟨hij, rfl⟩
        exact ⟨rfl, hij, rfl⟩
      rw [hfilt, card_empty]

/-- The strict linear order `v 0 < v 1` on `Fin 4`. -/
def strictOrderRel : Unit → Set (Fin 2 → Fin 4) := fun _ ↦ {v | v 0 < v 1}

private theorem strictOrderRel_aut_eq_one {g : Perm (Fin 4)}
    (hg : g ∈ relAut strictOrderRel) : g = 1 := by
  have hlt : ∀ a b : Fin 4, g a < g b ↔ a < b := by
    intro a b
    have := (mem_relAut.mp hg) () ![a, b]
    simpa [strictOrderRel, Function.comp_apply] using this
  have hg01 : (g 0).val < (g 1).val := (hlt 0 1).mpr (by decide)
  have hg12 : (g 1).val < (g 2).val := (hlt 1 2).mpr (by decide)
  have hg23 : (g 2).val < (g 3).val := (hlt 2 3).mpr (by decide)
  have h0 : g 0 = 0 := Fin.ext (by omega)
  have h1 : g 1 = 1 := Fin.ext (by omega)
  have h2 : g 2 = 2 := Fin.ext (by omega)
  have h3 : g 3 = 3 := Fin.ext (by omega)
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- Concrete `KDimWLSystem 2 strictOrderRel` instance using the discrete coherent configuration on
`Fin 4`. -/
def kDimWLSystemWitness : KDimWLSystem 2 strictOrderRel where
  hk := le_rfl
  Color _ := Fin 4 × Fin 4
  decColor _ := inferInstance
  skel _ := discreteCC
  skel_invariant _ g hg := by
    rw [strictOrderRel_aut_eq_one hg.1]
    exact Subgroup.one_mem _
  refines _ _ _ _ _ h := h
  indiv_singleton _ s _ y hy := by
    rw [ClassicalCC.vcolor_def, ClassicalCC.vcolor_def] at hy
    exact (Prod.ext_iff.mp hy).1
  st_aware _ _ _ _ h := by
    rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    rfl
  witness_split x y hxy _ :=
    ⟨∅, by simp, notMem_empty x, notMem_empty y, fun h ↦ by
      rw [ClassicalCC.vcolor_def, ClassicalCC.vcolor_def] at h
      exact hxy (Prod.ext_iff.mp h).1⟩
  step_bibd_aware _ _ cC _ _ _ := by
    have hcard : ∀ a b : Fin 4,
        a ∈ discreteCC.vcolorClass cC → b ∈ discreteCC.vcolorClass cC → a = b := by
      intro a b ha hb
      rw [ClassicalCC.mem_vcolorClass, ClassicalCC.vcolor_def] at ha hb
      exact (Prod.ext_iff.mp (ha.trans hb.symm)).1
    refine ⟨fun u₁ hu₁ u₂ hu₂ ↦ ?_, fun u₁ hu₁ w₁ hw₁ u₂ hu₂ w₂ hw₂ _ ↦ ?_⟩
    · obtain rfl := hcard u₁ u₂ hu₁ hu₂; rfl
    · obtain rfl := hcard u₁ u₂ hu₁ hu₂; obtain rfl := hcard w₁ w₂ hw₁ hw₂; rfl
  step_max_class_eq _ _ _ _ _ _ M₁ _ hM₁ _ hM₁_gt _ _ _ := by
    exfalso
    rcases hM₁ with ⟨c₁, rfl⟩
    have hc_le : #(discreteCC.vcolorClass c₁) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [ClassicalCC.mem_vcolorClass, ClassicalCC.vcolor_def] at ha hb
      exact (Prod.ext_iff.mp (ha.trans hb.symm)).1
    simp only [Fintype.card_fin] at hM₁_gt
    omega
  step_digraph_aware _ _ _ _ _ y₁ z₁ y₂ z₂ _ _ _ _ hcol := by
    rcases Prod.ext_iff.mp hcol with ⟨rfl, rfl⟩
    rfl

/-- **Non-vacuity of `KDimWLSystem` and `thm_design` joint hypotheses.** `kDimWLSystemWitness`
instantiates `KDimWLSystem 2 strictOrderRel` on `Fin 4` with `2 * 2 ≤ 4` and relative strong
symmetry defect `≥ 1 - 3 / 4` (every strongly symmetrical set of `relAut strictOrderRel = ⊥` has
size `≤ 1 ≤ 3`). -/
theorem kDimWLSystem_hyps :
    (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ∧
      2 * 2 ≤ Fintype.card (Fin 4) ∧
      (∀ U : Finset (Fin 4), StronglySymmetrical (relAut strictOrderRel) U →
        (#U : ℝ) ≤ (3 / 4 : ℝ) * (Fintype.card (Fin 4) : ℝ)) ∧
      Nonempty (KDimWLSystem 2 strictOrderRel) := by
  refine ⟨le_rfl, by simp, fun U hU ↦ ?_, ⟨kDimWLSystemWitness⟩⟩
  have hU_le : #U ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    have hswap : swap a b ∈ relAut strictOrderRel :=
      symOn_le_iff.mp (stronglySymmetrical_iff.mp hU).2 a ha b hb hab
    have h1 := strictOrderRel_aut_eq_one hswap
    exact hab (by
      have := congrArg (fun σ : Perm (Fin 4) ↦ σ a) h1
      simpa using this.symm)
  have hU_real : (#U : ℝ) ≤ 1 := by exact_mod_cast hU_le
  simp only [Fintype.card_fin]
  norm_num at *
  linarith

end Papers.arxiv_1512_03547
