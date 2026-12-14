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
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Papers.arxiv_1512_03547.Twins

/-!
# Section 8: Alternating Quotients of a Permutation Group (CFSG-free part)

Lemma `lem:topfactor`, Proposition `prop:affected-orbit`, Corollary `cor:affected` (Affected Orbit
Lemma) and Observation `obs:unique` (`main.tex:4716–5075`) of Babai, *Graph Isomorphism in
Quasipolynomial Time*.

## Main declarations

- `lem_topfactor`: if `G ≤ K₁ × ⋯ × K_m` is a subdirect product and `φ : G ↠ S` with `S`
  nonabelian simple, then some projection kernel `M_i` lies in `ker φ`, so some `K_i ↠ S`.
- `prop_affected_orbit`: for `φ : G ↠ H`, a `G`-orbit `Δ ∋ x` and `L = φ(G_x)`, every
  `ker φ`-orbit in `Δ` has length `|Δ| / |H : L|`.
- `IsGiantRep`, `IsAffected`, `cor_affected`: Corollary `cor:affected` (Affected Orbit Lemma) —
  for a giant representation `φ : G → Sym(k)` with `k ≥ 5` and an affected `G`-orbit `Δ`, every
  `ker φ`-orbit in `Δ` has length at most `|Δ| / k` (and `ker φ` is not transitive on `Δ`).
- `obs_unique`: for `|T|, |U| < n / 2`, `n ≥ 5`, `Alt(Ω)_(T) ≤ Sym(Ω)_U` implies `U ⊆ T`.

The remaining results of Section 8 are formalized in `PrimitiveTopQuotient.lean`,
`Unaffected.lean`, and `Structure.lean`. -/

public section

open Equiv Equiv.Perm Finset MulAction Pointwise

namespace Papers.arxiv_1512_03547

/-- A nonabelian simple group is perfect. -/
theorem commutator_top_eq_top_of_isSimpleGroup {S : Type*} [Group S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) : ⁅(⊤ : Subgroup S), ⊤⁆ = (⊤ : Subgroup S) := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ with h | h
  · obtain ⟨a, b, hab⟩ := hS
    have hle := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
    have := Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top a)) b (Subgroup.mem_top b)
    exact absurd this.symm hab
  · exact h

/-- **Lemma `lem:topfactor` (simple quotient of a subdirect product).** Let `G` be a subdirect
product of `K₁, …, K_m` (given by surjections `ψ_i : G → K_i` with trivial common kernel), with
`M_i = ker ψ_i`. If `φ : G → S` is an epimorphism onto a nonabelian simple group `S`, then
`M_i ≤ ker φ` for some `i`; in particular `K_i` admits an epimorphism onto `S`. -/
theorem lem_topfactor {G S ι : Type*} [Group G] [Group S] [IsSimpleGroup S] [Finite ι]
    {K : ι → Type*} [∀ i, Group (K i)] (ψ : ∀ i, G →* K i)
    (hψ : ∀ i, Function.Surjective (ψ i)) (hsub : ∀ g, (∀ i, ψ i g = 1) → g = 1)
    (φ : G →* S) (hφ : Function.Surjective φ) (hS : ∃ a b : S, a * b ≠ b * a) :
    ∃ i, (ψ i).ker ≤ φ.ker ∧ ∃ θ : K i →* S, Function.Surjective θ := by
  classical
  have := Fintype.ofFinite ι
  have hperf := commutator_top_eq_top_of_isSimpleGroup hS
  have key : ∃ i, (ψ i).ker ≤ φ.ker := by
    by_contra! h
    have htop : ∀ i, (ψ i).ker.map φ = ⊤ := fun i ↦ by
      have := (ψ i).normal_ker.map φ hφ
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((ψ i).ker.map φ) with h' | h'
      · exact absurd ((Subgroup.map_eq_bot_iff _).mp h') (h i)
      · exact h'
    -- iterated commutators of the `M_i` still map onto `S`
    have hind : ∀ s : Finset ι, ∃ L : Subgroup G, L.Normal ∧ (∀ i ∈ s, L ≤ (ψ i).ker) ∧
        L.map φ = ⊤ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨⊤, inferInstance, by simp, by rw [← MonoidHom.range_eq_map,
          MonoidHom.range_eq_top_of_surjective _ hφ]⟩
      | insert a s _ ih =>
        obtain ⟨L, hLn, hLle, hLmap⟩ := ih
        refine ⟨⁅L, (ψ a).ker⁆, inferInstance, fun i hi ↦ ?_, ?_⟩
        · have hc := Subgroup.commutator_le_inf L (ψ a).ker
          rcases mem_insert.mp hi with rfl | hi
          · exact hc.trans inf_le_right
          · exact hc.trans (inf_le_left.trans (hLle i hi))
        · rw [Subgroup.map_commutator, hLmap, htop a, hperf]
    obtain ⟨L, -, hL, hmap⟩ := hind univ
    have hLbot : L = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      exact Subgroup.mem_bot.mpr (hsub g fun i ↦ hL i (mem_univ i) hg)
    rw [hLbot, Subgroup.map_bot] at hmap
    exact bot_ne_top hmap
  obtain ⟨i, hi⟩ := key
  let e := QuotientGroup.quotientKerEquivOfSurjective (ψ i) (hψ i)
  refine ⟨i, hi, (QuotientGroup.lift (ψ i).ker φ hi).comp e.symm.toMonoidHom, fun s ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hφ s
  refine ⟨ψ i g, ?_⟩
  have he : e.symm (ψ i g) = (g : G ⧸ (ψ i).ker) := e.symm_apply_eq.mpr rfl
  simp [he]

/-- The `N`-orbit of `g • x` is the translate by `g` of the `N`-orbit of `x`, for normal `N`. -/
theorem orbit_normal_smul {G Ω : Type*} [Group G] [MulAction G Ω] (N : Subgroup G) [N.Normal]
    (g : G) (x : Ω) : orbit N (g • x) = (fun z ↦ g • z) '' orbit N x := by
  ext z
  simp only [mem_orbit_iff, Set.mem_image, Subgroup.smul_def, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨(g⁻¹ * n * g) • x, ⟨g⁻¹ * n * g, ?_, rfl⟩, by simp [mul_smul]⟩
    simpa using (inferInstance : N.Normal).conj_mem n hn g⁻¹
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨g * n * g⁻¹, (inferInstance : N.Normal).conj_mem n hn g, by simp [mul_smul]⟩

/-- **Proposition `prop:affected-orbit`.** Let `G` act on `Ω`, `φ : G → H` an epimorphism,
`Δ` the `G`-orbit of `x`, and `L = φ(G_x)`. Then every orbit of `ker φ` in `Δ` has length
`|Δ| / k` where `k = |H : L|`. -/
theorem prop_affected_orbit {G H Ω : Type*} [Group G] [Group H] [MulAction G Ω] (φ : G →* H)
    (hφ : Function.Surjective φ) (x y : Ω) (hfin : (orbit G x).Finite) (hy : y ∈ orbit G x) :
    (orbit φ.ker y).ncard * ((stabilizer G x).map φ).index = (orbit G x).ncard := by
  have _ := hfin
  set N := φ.ker
  set Gx := stabilizer G x
  -- the `(Gx ⊔ N)`-orbit of `x` is the `N`-orbit of `x`
  have horb : orbit (↥(Gx ⊔ N)) x = orbit N x := by
    ext z
    simp only [mem_orbit_iff, Subgroup.smul_def, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨n, hn, s, hs, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ((sup_comm Gx N) ▸ hk)
      exact ⟨n, hn, by rw [mul_smul, (mem_stabilizer_iff.mp hs)]⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, le_sup_right (a := Gx) hn, rfl⟩
  have hx : (orbit N x).ncard * ((stabilizer G x).map φ).index = (orbit G x).ncard := by
    rw [← horb, ← index_stabilizer, ← index_stabilizer, ← stabilizer_subgroupOf,
      ← Subgroup.relIndex, ← Subgroup.index_comap_of_surjective _ hφ, Subgroup.comap_map_eq]
    exact Subgroup.relIndex_mul_index le_sup_left
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hy
  rw [orbit_normal_smul, Set.ncard_image_of_injective _ (MulAction.injective g)]
  exact hx

/-- `φ : G →* Sym(k)` is a *giant representation* if `Alt(k) ≤ φ(G)` (Definition in §8.3). -/
def IsGiantRep {G : Type*} [Group G] {k : ℕ} (φ : G →* Perm (Fin k)) : Prop :=
  alternatingGroup (Fin k) ≤ φ.range

/-- `x ∈ Ω` is *affected* by `φ : G →* Sym(k)` if `Alt(k) ≰ φ(G_x)` (Definition in §8.3). -/
def IsAffected {G Ω : Type*} [Group G] [MulAction G Ω] {k : ℕ}
    (φ : G →* Perm (Fin k)) (x : Ω) : Prop :=
  ¬alternatingGroup (Fin k) ≤ (stabilizer G x).map φ

theorem isGiantRep_iff {G : Type*} [Group G] {k : ℕ} {φ : G →* Perm (Fin k)} :
    IsGiantRep φ ↔ alternatingGroup (Fin k) ≤ φ.range := Iff.rfl

theorem isAffected_iff {G Ω : Type*} [Group G] [MulAction G Ω] {k : ℕ}
    {φ : G →* Perm (Fin k)} {x : Ω} :
    IsAffected φ x ↔ ¬alternatingGroup (Fin k) ≤ (stabilizer G x).map φ := Iff.rfl

/-- For `k ≥ 5`, every proper subgroup of `Alt(k)` has index at least `k`. -/
private theorem index_ge_of_ne_top_alternating {k : ℕ} (hk : 5 ≤ k)
    (M : Subgroup (alternatingGroup (Fin k))) (hM : M ≠ ⊤) : k ≤ M.index := by
  classical
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  let act : alternatingGroup (Fin k) →* Perm (alternatingGroup (Fin k) ⧸ M) :=
    MulAction.toPermHom (alternatingGroup (Fin k)) (alternatingGroup (Fin k) ⧸ M)
  have hker_le : act.ker ≤ M := by
    intro g hg
    have h1 : g • ((1 : alternatingGroup (Fin k)) : alternatingGroup (Fin k) ⧸ M) =
        ((1 : alternatingGroup (Fin k)) : alternatingGroup (Fin k) ⧸ M) := by
      have := congrArg (fun p ↦ p ((1 : alternatingGroup (Fin k)) :
        alternatingGroup (Fin k) ⧸ M)) (MonoidHom.mem_ker.mp hg)
      simpa [act] using this
    change ((g * 1 : alternatingGroup (Fin k)) : alternatingGroup (Fin k) ⧸ M) =
      ((1 : alternatingGroup (Fin k)) : alternatingGroup (Fin k) ⧸ M) at h1
    rw [mul_one, QuotientGroup.eq] at h1
    simpa using M.inv_mem h1
  have hker : act.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal act.ker with h | h
    · exact h
    · exact absurd (eq_top_iff.mpr (h ▸ hker_le)) hM
  have hinj : Function.Injective act := (MonoidHom.ker_eq_bot_iff act).mp hker
  have hcard_le : Fintype.card (alternatingGroup (Fin k)) ≤
      Fintype.card (Perm (alternatingGroup (Fin k) ⧸ M)) :=
    Fintype.card_le_of_injective act hinj
  rw [Fintype.card_perm, show Fintype.card (alternatingGroup (Fin k) ⧸ M) = M.index by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]] at hcard_le
  have halt : 2 * Fintype.card (alternatingGroup (Fin k)) = k.factorial := by
    have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    simpa [Fintype.card_perm, Fintype.card_fin] using two_mul_card_alternatingGroup (α := Fin k)
  by_contra hlt
  have hle : M.index ≤ k - 1 := by omega
  have hfac_le : M.index.factorial ≤ (k - 1).factorial := Nat.factorial_le hle
  have hkfac : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hpos : 0 < (k - 1).factorial := Nat.factorial_pos _
  nlinarith

/-- **Corollary `cor:affected` (Affected Orbit Lemma).** Let `G` act on `Ω` and let
`φ : G →* Sym(k)` be a giant representation with `k ≥ 5`. If `Δ = orbit G x` is an affected
`G`-orbit (`x` is affected), then every orbit of `ker φ` in `Δ` has length at most `|Δ| / k`
(with denominator cleared: `|orbit (ker φ) y| * k ≤ |Δ|`), and if `Δ` is finite then `ker φ`
is not transitive on `Δ`. -/
theorem cor_affected {G Ω : Type*} [Group G] [MulAction G Ω] {k : ℕ}
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (hk : 5 ≤ k)
    {x y : Ω} (hfin : (orbit G x).Finite) (haff : IsAffected φ x) (hy : y ∈ orbit G x) :
    (orbit φ.ker y).ncard * k ≤ (orbit G x).ncard ∧ orbit φ.ker y ≠ orbit G x := by
  classical
  set L : Subgroup (Perm (Fin k)) := (stabilizer G x).map φ
  set A : Subgroup (Perm (Fin k)) := alternatingGroup (Fin k)
  set H : Subgroup (Perm (Fin k)) := φ.range
  have hM_ne : L.subgroupOf A ≠ ⊤ := by
    intro htop
    apply haff
    intro a ha
    have : (⟨a, ha⟩ : A) ∈ L.subgroupOf A := htop ▸ Subgroup.mem_top _
    exact this
  have hidxA : k ≤ (L.subgroupOf A).index := index_ge_of_ne_top_alternating hk _ hM_ne
  -- Embed `A / (L ∩ A)` into `H / (L ∩ H)` via `a ↦ a`.
  let ι : A →* H := Subgroup.inclusion hgiant
  let f : A ⧸ L.subgroupOf A → H ⧸ L.subgroupOf H :=
    Quotient.lift (fun a : A ↦ (ι a : H ⧸ L.subgroupOf H)) fun a₁ a₂ h ↦ by
      have hrel : a₁⁻¹ * a₂ ∈ L.subgroupOf A := QuotientGroup.leftRel_apply.mp h
      exact QuotientGroup.eq.mpr hrel
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ heq
    induction q₁ using QuotientGroup.induction_on with
    | H a₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H a₂ =>
        change (ι a₁ : H ⧸ L.subgroupOf H) = (ι a₂ : H ⧸ L.subgroupOf H) at heq
        rw [QuotientGroup.eq] at heq ⊢
        exact heq
  have hidxH : (L.subgroupOf A).index ≤ (L.subgroupOf H).index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf_inj
  have hmap_eq : (stabilizer G x).map φ.rangeRestrict = L.subgroupOf H := by
    ext ⟨h, hh⟩
    simp only [L, H, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨g, hg, hgh⟩
      exact ⟨g, hg, congrArg Subtype.val hgh⟩
    · rintro ⟨g, hg, hgh⟩
      exact ⟨g, hg, Subtype.ext hgh⟩
  have hker_eq : φ.rangeRestrict.ker = φ.ker := by
    ext g
    simp [MonoidHom.mem_ker]
  have horb := prop_affected_orbit φ.rangeRestrict φ.rangeRestrict_surjective x y hfin hy
  rw [hker_eq, hmap_eq] at horb
  have hle : (orbit φ.ker y).ncard * k ≤ (orbit G x).ncard := by
    calc (orbit φ.ker y).ncard * k
        ≤ (orbit φ.ker y).ncard * (L.subgroupOf H).index :=
          Nat.mul_le_mul_left _ (hidxA.trans hidxH)
      _ = (orbit G x).ncard := horb
  refine ⟨hle, fun heq ↦ ?_⟩
  rw [heq] at hle
  have hpos : 0 < (orbit G x).ncard := (Set.ncard_pos hfin).mpr ⟨x, mem_orbit_self x⟩
  nlinarith

/-- **Observation `obs:unique`.** Let `T, U ⊆ Ω` with `|T|, |U| < n / 2`, where `n = |Ω| ≥ 5`.
If `Alt(Ω)_(T) ≤ Sym(Ω)_U` (the pointwise stabilizer of `T` in `Alt(Ω)` fixes `U` setwise),
then `U ⊆ T`. -/
theorem obs_unique {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T U : Finset Ω}
    (hn : 5 ≤ Fintype.card Ω) (hT : 2 * #T < Fintype.card Ω) (hU : 2 * #U < Fintype.card Ω)
    (h : alternatingGroup Ω ⊓ fixingSubgroup (Perm Ω) (T : Set Ω) ≤
      stabilizer (Perm Ω) U) : U ⊆ T := by
  intro u hu
  by_contra huT
  have hTc : #Tᶜ = Fintype.card Ω - #T := card_compl T
  -- some point of `Ω \ T` lies outside `U`
  obtain ⟨w, hwT, hwU⟩ : ∃ w ∈ Tᶜ, w ∉ U := by
    by_contra! hc
    have := card_le_card (show Tᶜ ⊆ U from hc)
    omega
  have hwu : u ≠ w := fun e ↦ hwU (e ▸ hu)
  obtain ⟨c, hc⟩ : (Tᶜ \ {u, w}).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff {u, w} Tᶜ
    have := card_le_two (a := u) (b := w)
    omega
  simp only [mem_sdiff, mem_compl, mem_insert, mem_singleton, not_or] at hc
  rcases hc with ⟨hcT, hcu, hcw⟩
  rw [mem_compl] at hwT
  have hσ : cyc3 u w c ∈ alternatingGroup Ω ⊓ fixingSubgroup (Perm Ω) (T : Set Ω) := by
    refine Subgroup.mem_inf.mpr
      ⟨(isThreeCycle_cyc3 hwu (Ne.symm hcu) (Ne.symm hcw)).mem_alternatingGroup, ?_⟩
    rw [mem_fixingSubgroup_iff]
    intro z hz
    exact cyc3_apply_of_ne (fun e ↦ huT (e ▸ hz)) (fun e ↦ hwT (e ▸ hz))
      (fun e ↦ hcT (e ▸ hz))
  have hfix := mem_stabilizer_iff.mp (h hσ)
  have : cyc3 u w c • u ∈ cyc3 u w c • U := smul_mem_smul_finset hu
  rw [hfix, Perm.smul_def, cyc3_apply_left hwu (Ne.symm hcu)] at this
  exact hwU this

end Papers.arxiv_1512_03547
