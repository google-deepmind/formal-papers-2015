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

public import Papers.arxiv_1512_03547.CFSGPrerequisites
public import Papers.arxiv_1512_03547.TopAction
public import Papers.arxiv_1512_03547.Digraph
public import Papers.arxiv_1512_03547.Partitions
import Papers.arxiv_1512_03547.Unaffected
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Tactic.Linarith

/-!
# Section 10: The Method of Local Certificates

Section 10 (`main.tex:5471–6138`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `setStab`, `restrictToSubset`: the setwise stabilizer `G_A = φ⁻¹(Sym(Γ)_A)` and restriction
  homomorphism `ψ_A : G_A →* Sym(A)`.
- `IsFullSet`, `FullnessCert`, `NonFullnessCert`: fullness of a test set `A ⊆ Γ` with respect to
  a string `x : Ω → Σ`, and certificates of fullness (`K(A) ≤ Aut_G(x)`) and non-fullness
  (`M(A) ≤ Sym(A)`).
- `thm_local_certificates`: Theorem `thm:local-certificates` — via the iterative affected-set
  ("beard") construction and the Unaffected Stabilizer Theorem (`thm_unaffected`), every test set
  `A ⊆ Γ` of size `k ≥ 9` with `|Ω| < 2 ^ (k - 2)` admits either a fullness certificate `K(A)`
  (if `A` is full) or a non-fullness certificate `M(A)` (if `A` is not full).
- `sideburn`, `prop_mindeg5`: Proposition `prop:mindeg5` — for a full test set `A` with
  `|Γ| < 2 ^ (k - 2)`, `K(A)^Γ` contains a non-identity permutation supported inside `sideburn`,
  bounding its minimal degree by `|sideburn|`.
- `thm_aggregate`: Theorem `thm:aggregate` (`AggregateCertificates`) — aggregating local
  certificates over all `k`-subsets of `Γ` into the 4-way structural dichotomy (large sideburn,
  colored `4/5`-partition from orbits, giant / biregular orbital digraph on a dominant orbit via
  `cor_reg_defect`, or large fixed-point set with no full `k`-subsets feeding into
  `prop_localguide`).
-/

public section

open Equiv Equiv.Perm Finset MulAction

namespace Papers.arxiv_1512_03547

universe u v

/-! ### Setwise Stabilizer, Restriction to a Test Set, and Fullness Certificates -/

section LocalCertDefs

variable {G Ω Γ Alph : Type*} [Group G] [MulAction G Ω]

/-- The setwise stabilizer `G_A = {g ∈ G | (φ g) '' A = A}` of a subset `A ⊆ Γ` under
`φ : G →* Perm Γ`. -/
def setStab (φ : G →* Perm Γ) (A : Finset Γ) : Subgroup G where
  carrier := {g : G | ∀ γ : Γ, γ ∈ A ↔ φ g γ ∈ A}
  one_mem' _ := by simp
  mul_mem' {g₁ g₂} h₁ h₂ γ := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [map_mul, Perm.mul_apply, ← h₁, ← h₂]
  inv_mem' {g} hg γ := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have := hg ((φ g)⁻¹ γ)
    simpa [map_inv] using this.symm

theorem mem_setStab {φ : G →* Perm Γ} {A : Finset Γ} {g : G} :
    g ∈ setStab φ A ↔ ∀ γ : Γ, γ ∈ A ↔ φ g γ ∈ A := Iff.rfl

/-- Restriction homomorphism `ψ_A : G_A →* Perm A` of `φ : G →* Perm Γ` to an invariant subset
`A ⊆ Γ`. -/
def restrictToSubset (φ : G →* Perm Γ) (A : Finset Γ) : setStab φ A →* Perm A where
  toFun g :=
    { toFun := fun a ↦ ⟨φ g.1 a.1, (mem_setStab.mp g.2 a.1).mp a.2⟩
      invFun := fun a ↦ ⟨(φ g.1)⁻¹ a.1, by
        have h := mem_setStab.mp g.2 ((φ g.1)⁻¹ a.1)
        exact h.mpr (by simp)⟩
      left_inv := fun a ↦ Subtype.ext (by simp)
      right_inv := fun a ↦ Subtype.ext (by simp) }
  map_one' := by ext a; simp
  map_mul' g₁ g₂ := by ext a; simp

theorem restrictToSubset_apply (φ : G →* Perm Γ) (A : Finset Γ) (g : setStab φ A) (a : A) :
    (restrictToSubset φ A g a).1 = φ g.1 a.1 := by rfl

/-- The subgroup of `setStab φ A` consisting of global automorphisms of string `x : Ω → Alph`. -/
def autSetStab (φ : G →* Perm Γ) (x : Ω → Alph) (A : Finset Γ) : Subgroup (setStab φ A) :=
  (StringAut (G := G) x).comap (setStab φ A).subtype

/-- A test set `A ⊆ Γ` is *full* with respect to `(G, φ, x)` if `Aut_G(x)_A^A ≥ Alt(A)`. -/
def IsFullSet [DecidableEq Γ] (φ : G →* Perm Γ) (x : Ω → Alph) (A : Finset Γ) : Prop :=
  alternatingGroup A ≤ (autSetStab φ x A).map (restrictToSubset φ A)

/-- A *certificate of fullness* for `A` is a subgroup `K ≤ Aut_G(x) ⊓ G_A` whose image in `Perm A`
contains `Alt(A)`. -/
def FullnessCert [DecidableEq Γ] (φ : G →* Perm Γ) (x : Ω → Alph) (A : Finset Γ)
    (K : Subgroup G) : Prop :=
  K ≤ StringAut (G := G) x ∧ K ≤ setStab φ A ∧
    alternatingGroup A ≤ (K.comap (setStab φ A).subtype).map (restrictToSubset φ A)

theorem FullnessCert.le_setStab [DecidableEq Γ] {φ : G →* Perm Γ} {x : Ω → Alph} {A : Finset Γ}
    {K : Subgroup G} (hK : FullnessCert φ x A K) : K ≤ setStab φ A := hK.2.1

theorem fullnessCert_iff [DecidableEq Γ] {φ : G →* Perm Γ} {x : Ω → Alph} {A : Finset Γ}
    {K : Subgroup G} :
    FullnessCert φ x A K ↔
      K ≤ StringAut (G := G) x ∧ K ≤ setStab φ A ∧
        alternatingGroup A ≤ (K.comap (setStab φ A).subtype).map (restrictToSubset φ A) := Iff.rfl

/-- A *certificate of non-fullness* for `A` is a subgroup `M ≤ Perm A` such that `Alt(A) ≰ M` and
`Aut_G(x)_A^A ≤ M`. -/
def NonFullnessCert [DecidableEq Γ] (φ : G →* Perm Γ) (x : Ω → Alph) (A : Finset Γ)
    (M : Subgroup (Perm A)) : Prop :=
  ¬ alternatingGroup A ≤ M ∧ (autSetStab φ x A).map (restrictToSubset φ A) ≤ M

/-- A fullness certificate implies `A` is full. -/
theorem isFullSet_of_fullnessCert [DecidableEq Γ] {φ : G →* Perm Γ} {x : Ω → Alph} {A : Finset Γ}
    {K : Subgroup G} (hK : FullnessCert φ x A K) : IsFullSet φ x A := by
  refine hK.2.2.trans (Subgroup.map_mono ?_)
  intro g hg
  exact hK.1 hg

/-- A non-fullness certificate implies `A` is not full. -/
theorem not_isFullSet_of_nonFullnessCert [DecidableEq Γ] {φ : G →* Perm Γ} {x : Ω → Alph}
    {A : Finset Γ} {M : Subgroup (Perm A)} (hM : NonFullnessCert φ x A M) :
    ¬ IsFullSet φ x A :=
  fun hfull ↦ hM.1 (hfull.trans hM.2)

end LocalCertDefs

/-! ### Section 10.1: Theorem `thm:local-certificates` (Beard Iteration + Unaffected Stabilizer) -/

/-- Multiplicative equivalence `Perm A ≃* Perm B` induced by `e : A ≃ B`. -/
private def permCongrMulEquiv {A B : Type*} (e : A ≃ B) : Perm A ≃* Perm B where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by ext b; simp [Equiv.permCongr_apply]

/-- Helper: transporting `alternatingGroup A ≤ H.map ψ` along an equivalence `e : A ≃ Fin k`. -/
private theorem alt_le_map_equiv_iff {H A : Type*} [Group H] [Fintype A] [DecidableEq A]
    {k : ℕ} (e : A ≃ Fin k) (ψ : H →* Perm A) :
    alternatingGroup A ≤ ψ.range ↔
      alternatingGroup (Fin k) ≤ ((permCongrMulEquiv e).toMonoidHom.comp ψ).range := by
  constructor
  · intro h σ hσ
    let σ' : Perm A := (permCongrMulEquiv e).symm σ
    have hσ' : σ' ∈ alternatingGroup A := by
      rw [mem_alternatingGroup] at hσ ⊢
      simpa [σ', permCongrMulEquiv, Perm.sign_permCongr] using hσ
    obtain ⟨g, hg⟩ := h hσ'
    refine ⟨g, ?_⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hg, σ', MulEquiv.apply_symm_apply]
  · intro h σ hσ
    let σ' : Perm (Fin k) := permCongrMulEquiv e σ
    have hσ' : σ' ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup] at hσ ⊢
      simpa [σ', permCongrMulEquiv, Perm.sign_permCongr] using hσ
    obtain ⟨g, hg⟩ := h hσ'
    refine ⟨g, ?_⟩
    apply (permCongrMulEquiv e).injective
    simpa [σ'] using hg

/-- **Theorem `thm:local-certificates` (Local certificates with beard support).** Let `G` act on
a finite set `Ω`, let `φ : G →* Perm Γ`, let `x : Ω → Alph` be a string, and let `A ⊆ Γ` be a
test set of size `k ≥ 9` with `|Ω| < 2 ^ (k - 2)`. Then either:
- (a) `A` is full and admits a fullness certificate `K ≤ Aut_G(x) ⊓ G_A` with `Alt(A) ≤ K^A`
  that **fixes every `K`-unaffected point of `Ω` pointwise** (via `thm_unaffected`), or
- (b) `A` is not full and admits a non-fullness certificate `M ≤ Perm A` with `Alt(A) ≰ M` and
  `Aut_G(x)_A^A ≤ M`. -/
theorem thm_local_certificates {G : Type u} {Ω : Type v} {Γ Alph : Type*} [Group G] [Finite G]
    [MulAction G Ω] [Finite Ω] [DecidableEq Γ]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    (φ : G →* Perm Γ) (x : Ω → Alph) (A : Finset Γ) {k : ℕ}
    (hA : #A = k) (hk : 9 ≤ k) (hΩ : Nat.card Ω < 2 ^ (k - 2)) :
    (IsFullSet φ x A ∧ ∃ K : Subgroup G, FullnessCert φ x A K ∧
      ∀ g ∈ K, ∀ ω : Ω,
        alternatingGroup A ≤
          (K.comap (setStab φ A).subtype ⊓ stabilizer (setStab φ A) ω).map
            (restrictToSubset φ A) →
        g • ω = ω) ∨
    (¬ IsFullSet φ x A ∧ ∃ M : Subgroup (Perm A), NonFullnessCert φ x A M) := by
  classical
  have _ : Fintype Ω := Fintype.ofFinite Ω
  have hcardA : Fintype.card A = k := by rw [Fintype.card_coe, hA]
  let eA : A ≃ Fin k := Fintype.equivFinOfCardEq hcardA
  -- Beard iteration by strong induction on `|Ω \ W|`:
  -- Maintain `W : Finset Ω` and `H : Subgroup (setStab φ A)` such that:
  -- (1) `autSetStab φ x A ≤ H`,
  -- (2) `W` is `H`-invariant,
  -- (3) `∀ g ∈ H, ∀ ω ∈ W, x (g.1⁻¹ • ω) = x ω`.
  suffices hbeard : ∀ n : ℕ, ∀ (W : Finset Ω) (H : Subgroup (setStab φ A)),
      #(Wᶜ) = n →
      autSetStab φ x A ≤ H →
      (∀ g ∈ H, ∀ ω : Ω, ω ∈ W ↔ g.1 • ω ∈ W) →
      (∀ g ∈ H, ∀ ω ∈ W, x (g.1⁻¹ • ω) = x ω) →
      (∃ K : Subgroup G, FullnessCert φ x A K ∧
        ∀ g ∈ K, ∀ ω : Ω,
          alternatingGroup A ≤
            (K.comap (setStab φ A).subtype ⊓ stabilizer (setStab φ A) ω).map
              (restrictToSubset φ A) →
          g • ω = ω) ∨
      (∃ M : Subgroup (Perm A), NonFullnessCert φ x A M) by
    rcases hbeard (Fintype.card Ω) ∅ ⊤ (by simp) le_top
      (fun _ _ _ ↦ by simp) (fun _ _ _ h ↦ (notMem_empty _ h).elim) with
      ⟨K, hK, hKfix⟩ | ⟨M, hM⟩
    · exact Or.inl ⟨isFullSet_of_fullnessCert hK, K, hK, hKfix⟩
    · exact Or.inr ⟨not_isFullSet_of_nonFullnessCert hM, M, hM⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W H hWcard hAutH hW_inv hHx
    -- Check whether `Alt(A) ≤ H.map (restrictToSubset φ A)`.
    by_cases hgiant : alternatingGroup A ≤ H.map (restrictToSubset φ A)
    · -- `H` induces a giant on `A`: let `ψH : H →* Perm (Fin k)` be the induced giant rep.
      let ψH : H →* Perm (Fin k) :=
        ((permCongrMulEquiv eA).toMonoidHom.comp (restrictToSubset φ A)).comp H.subtype
      have hψH_giant : IsGiantRep ψH := by
        rw [isGiantRep_iff]
        have h1 : alternatingGroup A ≤ ((restrictToSubset φ A).comp H.subtype).range := by
          intro σ hσ
          obtain ⟨g, hgH, hge⟩ := Subgroup.mem_map.mp (hgiant hσ)
          exact ⟨⟨g, hgH⟩, hge⟩
        have h2 := (alt_le_map_equiv_iff eA ((restrictToSubset φ A).comp H.subtype)).mp h1
        simpa [ψH, MonoidHom.comp_assoc] using h2
      -- Define the affected set `Aff = {ω : Ω | IsAffected ψH ω}` as a `Finset Ω`.
      let Aff : Finset Ω := univ.filter fun ω : Ω ↦ IsAffected ψH ω
      by_cases hsub : Aff ⊆ W
      · -- Beard stabilized! Apply `thm_unaffected` to `(H, ψH)` acting on `Ω`.
        left
        have horb_lt : ∀ ω : Ω, Nat.card (orbit H ω) < 2 ^ (k - 2) := by
          intro ω
          exact lt_of_le_of_lt (Nat.card_le_card_of_injective (α := orbit H ω) (β := Ω)
            Subtype.val Subtype.val_injective) hΩ
        have hunaff := thm_unaffected hOS hSchreier hGL hk horb_lt ψH hψH_giant
        let D : Set Ω := {ω : Ω | ¬ IsAffected ψH ω}
        let K_H : Subgroup H := fixingSubgroup H D
        let K : Subgroup G := (K_H.map H.subtype).map (setStab φ A).subtype
        refine ⟨K, ⟨?_, ?_, ?_⟩, ?_⟩
        · -- `K ≤ StringAut x`: every `g ∈ K` fixes `D ⊇ Wᶜ` pointwise and preserves `x` on `W`.
          intro g hg
          rcases Subgroup.mem_map.mp hg with ⟨g₁, hg₁, rfl⟩
          rcases Subgroup.mem_map.mp hg₁ with ⟨g₂, hg₂, rfl⟩
          rw [mem_stringAut_iff]
          ext ω
          rw [strAct_apply]
          change x (g₂.1.1⁻¹ • ω) = x ω
          by_cases hωW : ω ∈ W
          · exact hHx g₂.1 g₂.2 ω hωW
          · have hωD : ω ∈ D := by
              intro haff
              exact hωW (hsub (mem_filter.mpr ⟨mem_univ ω, haff⟩))
            have hfix : g₂⁻¹ • ω = ω :=
              (mem_fixingSubgroup_iff H).mp (K_H.inv_mem hg₂) ω hωD
            change x (g₂⁻¹ • ω) = x ω
            rw [hfix]
        · -- `K ≤ setStab φ A` by construction.
          intro g hg
          rcases Subgroup.mem_map.mp hg with ⟨g₁, -, rfl⟩
          exact g₁.2
        · -- `Alt(A) ≤ (K.comap (setStab φ A).subtype).map (restrictToSubset φ A)`.
          have hrange : alternatingGroup (Fin k) ≤ (ψH.comp K_H.subtype).range := by
            intro σ hσ
            obtain ⟨g, hg, hσ_eq⟩ := Subgroup.mem_map.mp (hunaff hσ)
            exact ⟨⟨g, hg⟩, hσ_eq⟩
          have hA_le := (alt_le_map_equiv_iff eA
            (((restrictToSubset φ A).comp H.subtype).comp K_H.subtype)).mpr (by
              simpa [ψH, MonoidHom.comp_assoc] using hrange)
          intro σ hσ
          obtain ⟨g, hg⟩ := hA_le hσ
          refine ⟨g.1.1, ?_, hg⟩
          change g.1.1.1 ∈ K
          exact Subgroup.mem_map.mpr ⟨g.1.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩, rfl⟩
        · -- Every `g ∈ K` fixes every `K`-unaffected point `ω : Ω` pointwise.
          intro g hg ω hω_unaff
          rcases Subgroup.mem_map.mp hg with ⟨g₁, hg₁, rfl⟩
          rcases Subgroup.mem_map.mp hg₁ with ⟨g₂, hg₂, rfl⟩
          have hωD : ω ∈ D := by
            change ¬ IsAffected ψH ω
            rw [isAffected_iff, not_not]
            intro τ hτ
            have hτA : (permCongrMulEquiv eA).symm τ ∈ alternatingGroup A := by
              rw [mem_alternatingGroup] at hτ ⊢
              simpa [permCongrMulEquiv] using hτ
            obtain ⟨a, ⟨haK, ha_stab⟩, ha_eq⟩ := Subgroup.mem_map.mp (hω_unaff hτA)
            rcases Subgroup.mem_map.mp haK with ⟨a₁, ha₁, ha₁_eq⟩
            rcases Subgroup.mem_map.mp ha₁ with ⟨a₂, -, ha₂_eq⟩
            have ha_val : a = a₂.1 :=
              Subtype.ext (ha₁_eq.symm.trans (congrArg Subtype.val ha₂_eq.symm))
            refine ⟨a₂, ?_, ?_⟩
            · change a₂.1.1 • ω = ω
              have hfix : a.1 • ω = ω := ha_stab
              rwa [ha_val] at hfix
            · change (permCongrMulEquiv eA) (restrictToSubset φ A a₂.1) = τ
              rw [← ha_val, ha_eq]
              simp
          exact (mem_fixingSubgroup_iff H).mp hg₂ ω hωD
      · -- Beard grows: `W' = W ∪ Aff` has `#(W'ᶜ) < #(Wᶜ) = n`.
        let W' : Finset Ω := W ∪ Aff
        have hW'_lt : #(W'ᶜ) < n := by
          rw [← hWcard]
          apply card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨compl_subset_compl.mpr subset_union_left, fun heq ↦ hsub ?_⟩
          have hWeq : W' = W := compl_injective heq
          intro ω hω
          rw [← hWeq]
          exact mem_union_right W hω
        -- `Aff` is `H`-invariant because `IsAffected` is constant on `H`-orbits.
        have hAff_inv : ∀ (g : H) (ω : Ω), ω ∈ Aff ↔ g • ω ∈ Aff := by
          intro g ω
          simp only [Aff, mem_filter, mem_univ, true_and, isAffected_iff]
          constructor <;> intro h hge
          · apply h
            intro σ hσ
            have hconj_mem : ψH g * σ * (ψH g)⁻¹ ∈ alternatingGroup (Fin k) := by
              rw [mem_alternatingGroup] at hσ ⊢
              simp [map_mul, map_inv, hσ]
            obtain ⟨h', hh', hh'_eq⟩ := Subgroup.mem_map.mp (hge hconj_mem)
            refine Subgroup.mem_map.mpr ⟨g⁻¹ * h' * g, ?_, ?_⟩
            · rw [mem_stabilizer_iff] at hh' ⊢
              rw [mul_smul, mul_smul, hh', inv_smul_smul]
            · simp [map_mul, map_inv, hh'_eq, mul_assoc]
          · apply h
            intro σ hσ
            have hconj_mem : (ψH g)⁻¹ * σ * ψH g ∈ alternatingGroup (Fin k) := by
              rw [mem_alternatingGroup] at hσ ⊢
              simp [map_mul, map_inv, hσ]
            obtain ⟨h', hh', hh'_eq⟩ := Subgroup.mem_map.mp (hge hconj_mem)
            refine Subgroup.mem_map.mpr ⟨g * h' * g⁻¹, ?_, ?_⟩
            · rw [mem_stabilizer_iff] at hh' ⊢
              rw [mul_smul, mul_smul, inv_smul_smul, hh']
            · simp [map_mul, map_inv, hh'_eq, mul_assoc]
        -- Therefore `W' = W ∪ Aff` is `H`-invariant!
        have hW'_inv : ∀ g ∈ H, ∀ ω : Ω, ω ∈ W' ↔ g.1 • ω ∈ W' := by
          intro g hg ω
          simp only [W', mem_union]
          exact or_congr (hW_inv g hg ω) (hAff_inv ⟨g, hg⟩ ω)
        -- Build `H' ≤ H` consisting of elements preserving `x` on `W'`.
        let H' : Subgroup (setStab φ A) :=
          { carrier := {g : setStab φ A | g ∈ H ∧ ∀ ω ∈ W', x (g.1⁻¹ • ω) = x ω}
            one_mem' := ⟨H.one_mem, fun _ _ ↦ by simp⟩
            mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
              simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
              refine ⟨H.mul_mem h₁.1 h₂.1, fun ω hω ↦ ?_⟩
              rw [Subgroup.coe_mul, mul_inv_rev, mul_smul]
              have hg₁ω : g₁.1⁻¹ • ω ∈ W' := by
                rw [hW'_inv g₁ h₁.1 (g₁.1⁻¹ • ω), smul_inv_smul]; exact hω
              rw [h₂.2 _ hg₁ω, h₁.2 _ hω]
            inv_mem' := fun {g} hg ↦ by
              simp only [Set.mem_ofPred_eq] at hg ⊢
              refine ⟨H.inv_mem hg.1, fun ω hω ↦ ?_⟩
              have hgω : g.1 • ω ∈ W' := (hW'_inv g hg.1 ω).mp hω
              have := hg.2 (g.1 • ω) hgω
              simpa [inv_smul_smul] using this.symm }
        have hAutH' : autSetStab φ x A ≤ H' := by
          intro g hg
          refine ⟨hAutH hg, fun ω _ ↦ ?_⟩
          have hgx : strAct g.1 x = x := (mem_stringAut_iff).mp hg
          have hgxω := congrFun hgx ω
          rwa [strAct_apply] at hgxω
        exact ih #(W'ᶜ) hW'_lt W' H' rfl hAutH'
          (fun g hg ω ↦ hW'_inv g hg.1 ω) (fun g hg ω hω ↦ hg.2 ω hω)
    · -- `Alt(A) ≰ H.map (restrictToSubset φ A)`: `M = H.map (restrictToSubset φ A)` is a
      -- non-fullness certificate!
      right
      exact ⟨H.map (restrictToSubset φ A), hgiant, Subgroup.map_mono hAutH⟩

/-! ### Section 10.1: Sideburn and Proposition `prop:mindeg5` -/

/-- The *sideburn* `wtw(A) ⊆ Γ` of a fullness certificate `K` for `A ⊆ Γ`: the set of elements
of `Γ` affected by `K` acting on `Γ` via `φ` with respect to the giant representation
`K →* Perm A`. -/
noncomputable def sideburn {G Γ : Type*} [Group G] [Fintype Γ] [DecidableEq Γ]
    (φ : G →* Perm Γ) (A : Finset Γ) (K : Subgroup G) (hK : K ≤ setStab φ A) : Finset Γ := by
  classical
  let _ : MulAction K Γ := MulAction.compHom Γ (φ.comp K.subtype)
  let ψK : K →* Perm A := (restrictToSubset φ A).comp (Subgroup.inclusion hK)
  exact univ.filter fun γ : Γ ↦
    ¬ alternatingGroup A ≤ (stabilizer K γ).map ψK

/-- **Proposition `prop:mindeg5`.** Let `A ⊆ Γ` be a full test set of size `k ≥ 9` with
`|Γ| < 2 ^ (k - 2)` and fullness certificate `K ≤ Aut_G(x) ⊓ G_A`. Then `K.map φ` contains a
non-identity permutation `σ ≠ 1` whose support is contained in `sideburn φ A K hK`, so the minimal
degree of `K^Γ` is at most `|sideburn φ A K hK|`. -/
theorem prop_mindeg5 {G : Type u} {Ω : Type v} {Γ Alph : Type*} [Group G] [Finite G]
    [MulAction G Ω] [Fintype Γ] [DecidableEq Γ]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    (φ : G →* Perm Γ) (x : Ω → Alph) (A : Finset Γ) {k : ℕ}
    (hA : #A = k) (hk : 9 ≤ k) (hΓ : Nat.card Γ < 2 ^ (k - 2))
    (K : Subgroup G) (hK : FullnessCert φ x A K) :
    ∃ σ ∈ K.map φ, σ ≠ 1 ∧ ∀ γ : Γ, σ γ ≠ γ → γ ∈ sideburn φ A K hK.le_setStab := by
  classical
  let _ : MulAction K Γ := MulAction.compHom Γ (φ.comp K.subtype)
  have hcardA : Fintype.card A = k := by rw [Fintype.card_coe, hA]
  let eA : A ≃ Fin k := Fintype.equivFinOfCardEq hcardA
  let ψA : K →* Perm A := (restrictToSubset φ A).comp (Subgroup.inclusion hK.2.1)
  let ψK : K →* Perm (Fin k) := (permCongrMulEquiv eA).toMonoidHom.comp ψA
  have hψK_giant : IsGiantRep ψK := by
    rw [isGiantRep_iff]
    have h1 : alternatingGroup A ≤ ψA.range := by
      intro σ hσ
      obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp (hK.2.2 hσ)
      exact ⟨⟨g.1, hg⟩, hge⟩
    exact (alt_le_map_equiv_iff eA ψA).mp h1
  have horb_lt : ∀ γ : Γ, Nat.card (orbit K γ) < 2 ^ (k - 2) := by
    intro γ
    exact lt_of_le_of_lt (Nat.card_le_card_of_injective (α := orbit K γ) (β := Γ)
      Subtype.val Subtype.val_injective) hΓ
  have hunaff := thm_unaffected hOS hSchreier hGL hk horb_lt ψK hψK_giant
  -- Pick a non-identity element `τ ∈ alternatingGroup (Fin k)`.
  let τ : Perm (Fin k) :=
    Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hτ_mem : τ ∈ alternatingGroup (Fin k) := by
    rw [mem_alternatingGroup, map_mul,
      sign_swap (by intro h; simp [Fin.ext_iff] at h),
      sign_swap (by intro h; simp [Fin.ext_iff] at h)]
    decide
  have hτ_ne : τ ≠ 1 := by
    intro h
    have h0 := congrArg (fun σ : Perm (Fin k) ↦ (σ ⟨0, by omega⟩).val) h
    simp [τ, Perm.mul_apply, Equiv.swap_apply_def] at h0
  obtain ⟨g, hg_fix, hg_eq⟩ := Subgroup.mem_map.mp (hunaff hτ_mem)
  refine ⟨φ g.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩, ?_, ?_⟩
  · -- `φ g.1 ≠ 1` since `ψK g = τ ≠ 1`.
    intro h1
    apply hτ_ne
    rw [← hg_eq]
    have hψA1 : ψA g = 1 := by
      ext a
      change φ g.1 a.1 = a.1
      rw [h1]; rfl
    change (permCongrMulEquiv eA) (ψA g) = 1
    rw [hψA1, map_one]
  · -- Support of `φ g.1` lies inside `sideburn φ A K hK.2.1`.
    intro γ hγ
    by_contra hnot
    have hunaff_γ : ¬ IsAffected ψK γ := by
      intro haff
      apply hnot
      simp only [sideburn, mem_filter, mem_univ, true_and]
      intro hle
      apply isAffected_iff.mp haff
      have h1 : alternatingGroup A ≤ (ψA.comp (stabilizer K γ).subtype).range := by
        intro σ hσ
        obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.mp (hle hσ)
        exact ⟨⟨u, hu⟩, hue⟩
      have h2 := (alt_le_map_equiv_iff eA (ψA.comp (stabilizer K γ).subtype)).mp h1
      intro σ hσ
      obtain ⟨u, hu⟩ := h2 hσ
      exact Subgroup.mem_map.mpr ⟨u.1, u.2, hu⟩
    have hfix : g • γ = γ := (mem_fixingSubgroup_iff K).mp hg_fix γ hunaff_γ
    exact hγ hfix

/-! ### Section 10.2: Theorem `thm:aggregate` (`AggregateCertificates`) -/

/-- The 4-way structural outcome of `AggregateCertificates` (`thm:aggregate`) for a subgroup
`F_Γ = F.map φ ≤ Perm Γ` generated by the fullness certificates of all full `k`-subsets:
1. **Case 1 (Large sideburn)**: some full `k`-subset `A` has `5 * |sideburn A| ≥ |Γ|`;
2. **Case 2a (Balanced orbits)**: `Γ` admits a colored `4/5`-partition (from the orbits of `F_Γ`);
3. **Case 2b1 (Dominant 2-transitive giant orbit)**: `F_Γ` has a dominant orbit `C ⊆ Γ`
   (`5 * |C| > 4 * |Γ|`) on which `F_Γ` acts 2-transitively (and hence as a giant under Bochert's
   theorem when `|C| ≥ 217`);
4. **Case 2b2 (Dominant non-2-transitive orbit)**: `F_Γ` has a dominant orbit `C ⊆ Γ`
   (`5 * |C| > 4 * |Γ|`) admitting a nontrivial irreflexive biregular orbital digraph on `C` with
   relative symmetry defect `≥ 1/2` (by `cor_reg_defect`);
5. **Case 2c (Large fixed-point set)**: the fixed-point set `D = {γ | ∀ σ ∈ F_Γ, σ γ = γ}` has
   `5 * |D| ≥ 4 * |Γ|` and contains no full `k`-subset (feeding directly into `prop_localguide`). -/
def AggregateOutcome {G Ω Γ Alph : Type*} [Group G] [MulAction G Ω] [Fintype Γ] [DecidableEq Γ]
    (φ : G →* Perm Γ) (x : Ω → Alph) (k : ℕ) (F : Subgroup G) : Prop :=
  let F_Γ : Subgroup (Perm Γ) := F.map φ
  -- Case 1: large sideburn from a certificate `K ≤ F`
  (∃ (A : Finset Γ) (K : Subgroup G) (hK : FullnessCert φ x A K),
      K ≤ F ∧ #A = k ∧ Fintype.card Γ ≤ 5 * #(sideburn φ A K hK.le_setStab)) ∨
  -- Case 2a: `F_Γ`-invariant colored `4/5`-partition of `Γ`
  (∃ (C : Type) (_ : DecidableEq C) (P : ColoredPartition Γ C) (_ : DecidableRel P.equiv.r),
      P.IsInvariantUnder F_Γ ∧ P.IsAlphaPartition (4 / 5 : ℝ)) ∨
  -- Case 2b1: dominant `F_Γ`-orbit `C` (`|C| > 4m/5`) on which `F_Γ` is 2-transitive
  (∃ C : Finset Γ, 4 * Fintype.card Γ < 5 * #C ∧
      (∀ σ ∈ F_Γ, ∀ γ : Γ, σ γ ∈ C ↔ γ ∈ C) ∧
      (∀ γ₁ ∈ C, ∀ γ₂ ∈ C, ∃ σ ∈ F_Γ, σ γ₁ = γ₂) ∧
      (∀ a₁ ∈ C, ∀ b₁ ∈ C, a₁ ≠ b₁ → ∀ a₂ ∈ C, ∀ b₂ ∈ C, a₂ ≠ b₂ →
        ∃ σ ∈ F_Γ, σ a₁ = a₂ ∧ σ b₁ = b₂)) ∨
  -- Case 2b2: dominant `F_Γ`-orbit `C` (`|C| > 4m/5`) with an `F_Γ`-invariant nontrivial
  -- biregular orbital digraph of relative symmetry defect `≥ 1/2`
  (∃ (C : Finset Γ) (hC_inv : ∀ σ ∈ F_Γ, ∀ γ : Γ, σ γ ∈ C ↔ γ ∈ C) (R : C → C → Prop),
      4 * Fintype.card Γ < 5 * #C ∧
      (∀ u : C, ¬ R u u) ∧
      (∀ σ (hσ : σ ∈ F_Γ) (u v : C),
        R ⟨σ u.1, (hC_inv σ hσ u.1).mpr u.2⟩ ⟨σ v.1, (hC_inv σ hσ v.1).mpr v.2⟩ ↔ R u v) ∧
      (∀ T : Finset C, IsDefectSet (digraphAut R) T → Fintype.card C ≤ 2 * #T)) ∨
  -- Case 2c: fixed-point set `D` of size `≥ 4m/5` with no full `k`-subset
  (∃ D : Finset Γ, 4 * Fintype.card Γ ≤ 5 * #D ∧
      (∀ γ ∈ D, ∀ σ ∈ F_Γ, σ γ = γ) ∧
      (∀ A : Finset Γ, A ⊆ D → #A = k → ¬ IsFullSet φ x A))

/-- **Theorem `thm:aggregate` (`AggregateCertificates`).** Let `φ : G →* Perm Γ`, `x : Ω → Σ`,
`9 ≤ k`, `8 ≤ |Γ|`, and let `F ≤ G` be a subgroup containing a fullness certificate `K(A)` for
every full `k`-subset `A ⊆ Γ` (as provided by `thm_local_certificates`). Then `F` satisfies the
`F_Γ`-invariant 5-way structural dichotomy `AggregateOutcome φ x k F`. -/
theorem thm_aggregate {G Ω Γ Alph : Type*} [Group G] [MulAction G Ω] [Fintype Γ] [DecidableEq Γ]
    (φ : G →* Perm Γ) (x : Ω → Alph) {k : ℕ} (hk : 9 ≤ k) (hΓ8 : 8 ≤ Fintype.card Γ)
    (F : Subgroup G)
    (hF_certs : ∀ A : Finset Γ, #A = k → IsFullSet φ x A →
      ∃ K : Subgroup G, FullnessCert φ x A K ∧ K ≤ F) :
    AggregateOutcome φ x k F := by
  classical
  set F_Γ : Subgroup (Perm Γ) := F.map φ with hF_Γ_def
  -- Case 1: check if any full `k`-subset has a large sideburn (`|sideburn| ≥ m / 5`) from `K ≤ F`.
  by_cases hcase1 : ∃ (A : Finset Γ) (K : Subgroup G) (hK : FullnessCert φ x A K),
      K ≤ F ∧ #A = k ∧ Fintype.card Γ ≤ 5 * #(sideburn φ A K hK.le_setStab)
  · exact Or.inl hcase1
  -- Case 2: examine the orbits of `F_Γ` on `Γ`.
  let orb : Γ → Finset Γ := fun γ ↦ univ.filter fun δ : Γ ↦ ∃ σ ∈ F_Γ, σ γ = δ
  have horb_refl : ∀ γ : Γ, γ ∈ orb γ := fun γ ↦
    mem_filter.mpr ⟨mem_univ γ, 1, F_Γ.one_mem, rfl⟩
  have horb_eq : ∀ γ δ : Γ, δ ∈ orb γ → orb δ = orb γ := by
    intro γ δ hδ
    obtain ⟨σ, hσ, rfl⟩ := (mem_filter.mp hδ).2
    ext z
    simp only [orb, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ * σ, F_Γ.mul_mem hτ hσ, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ * σ⁻¹, F_Γ.mul_mem hτ (F_Γ.inv_mem hσ), by simp⟩
  -- Define the fixed-point set `D = {γ | ∀ σ ∈ F_Γ, σ γ = γ}` (the singleton orbits).
  let D : Finset Γ := univ.filter fun γ : Γ ↦ ∀ σ ∈ F_Γ, σ γ = γ
  -- Check Case 2c: `4 * |Γ| ≤ 5 * |D|`.
  by_cases hD_big : 4 * Fintype.card Γ ≤ 5 * #D
  · right; right; right; right
    refine ⟨D, hD_big, fun γ hγ ↦ (mem_filter.mp hγ).2, fun A hAD hAk hfull ↦ ?_⟩
    obtain ⟨K, hK, hKF⟩ := hF_certs A hAk hfull
    -- Since `#A = k ≥ 9`, pick a non-identity element `σ ∈ alternatingGroup A`.
    have hcardA : Fintype.card A = k := by rw [Fintype.card_coe, hAk]
    let eA : A ≃ Fin k := Fintype.equivFinOfCardEq hcardA
    let τ : Perm (Fin k) :=
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    let σA : Perm A := (permCongrMulEquiv eA).symm τ
    have hσA_alt : σA ∈ alternatingGroup A := by
      rw [mem_alternatingGroup]
      have hτ_sign : Perm.sign τ = 1 := by
        rw [map_mul, sign_swap (by intro h; simp [Fin.ext_iff] at h),
          sign_swap (by intro h; simp [Fin.ext_iff] at h)]
        decide
      simpa [σA, permCongrMulEquiv, Perm.sign_permCongr] using hτ_sign
    obtain ⟨g, hgK, hge⟩ := Subgroup.mem_map.mp (hK.2.2 hσA_alt)
    -- `φ g.1 ∈ F_Γ` fixes every element of `D ⊇ A`, so `σA = 1`, contradicting `τ ≠ 1`!
    have hσA_one : σA = 1 := by
      ext a
      rw [← hge]
      change φ g.1 a.1 = a.1
      exact (mem_filter.mp (hAD a.2)).2 (φ g.1) (Subgroup.mem_map.mpr ⟨g.1, hKF hgK, rfl⟩)
    have hτ_one : τ = 1 := by
      have := congrArg (permCongrMulEquiv eA) hσA_one
      simpa [σA] using this
    have h0 := congrArg (fun ρ : Perm (Fin k) ↦ (ρ ⟨0, by omega⟩).val) hτ_one
    simp [τ, Perm.mul_apply, Equiv.swap_apply_def] at h0
  -- Now `5 * |D| < 4 * |Γ|`, so the nontrivial orbits cover `> |Γ| / 5` elements!
  -- Check Case 2a vs Case 2b: does some orbit `C = orb γ₀` have `4 * |Γ| < 5 * #C`?
  by_cases hdom_orb : ∃ γ₀ : Γ, 4 * Fintype.card Γ < 5 * #(orb γ₀)
  · -- Case 2b: dominant orbit `C = orb γ₀` of size `> 4m/5`.
    obtain ⟨γ₀, hC_big⟩ := hdom_orb
    set C := orb γ₀ with hC_def
    have hC_trans : ∀ γ₁ ∈ C, ∀ γ₂ ∈ C, ∃ σ ∈ F_Γ, σ γ₁ = γ₂ := by
      intro γ₁ hγ₁ γ₂ hγ₂
      obtain ⟨σ₁, hσ₁, rfl⟩ := (mem_filter.mp hγ₁).2
      obtain ⟨σ₂, hσ₂, rfl⟩ := (mem_filter.mp hγ₂).2
      exact ⟨σ₂ * σ₁⁻¹, F_Γ.mul_mem hσ₂ (F_Γ.inv_mem hσ₁), by simp⟩
    have hC_inv_iff : ∀ σ ∈ F_Γ, ∀ γ : Γ, σ γ ∈ C ↔ γ ∈ C := by
      intro σ hσ γ
      constructor
      · intro hγ
        obtain ⟨τ, hτ, hτ_eq⟩ := (mem_filter.mp hγ).2
        refine mem_filter.mpr ⟨mem_univ _, σ⁻¹ * τ, F_Γ.mul_mem (F_Γ.inv_mem hσ) hτ, ?_⟩
        change σ⁻¹ (τ γ₀) = γ
        rw [hτ_eq]; simp
      · intro hγ
        obtain ⟨τ, hτ, rfl⟩ := (mem_filter.mp hγ).2
        exact mem_filter.mpr ⟨mem_univ _, σ * τ, F_Γ.mul_mem hσ hτ, rfl⟩
    by_cases h2trans : ∀ a₁ ∈ C, ∀ b₁ ∈ C, a₁ ≠ b₁ → ∀ a₂ ∈ C, ∀ b₂ ∈ C, a₂ ≠ b₂ →
        ∃ σ ∈ F_Γ, σ a₁ = a₂ ∧ σ b₁ = b₂
    · -- Case 2b1: `F_Γ` is 2-transitive on `C`!
      right; right; left
      exact ⟨C, hC_big, hC_inv_iff, hC_trans, h2trans⟩
    · -- Case 2b2: `F_Γ` is transitive on `C` but NOT 2-transitive!
      -- Pick `(a₁, b₁)` and `(a₂, b₂)` in distinct off-diagonal orbitals on `C`.
      right; right; right; left
      push Not at h2trans
      obtain ⟨a₁, ha₁, b₁, hb₁, hab₁, a₂, ha₂, b₂, hb₂, hab₂, hno_orb⟩ := h2trans
      -- Define the orbital digraph `R : C → C → Prop` containing `(a₁, b₁)`.
      let R : C → C → Prop := fun u v ↦ ∃ σ ∈ F_Γ, σ a₁ = u.1 ∧ σ b₁ = v.1
      have hirrefl : ∀ u : C, ¬ R u u := by
        rintro u ⟨σ, -, h1, h2⟩
        exact hab₁ (σ.injective (h1.trans h2.symm))
      -- `R` is nontrivial: `R ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩` holds and `¬ R ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩` holds.
      have hnt : ∃ u v : C, u ≠ v ∧ R u v :=
        ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, fun h ↦ hab₁ (congrArg Subtype.val h), 1, F_Γ.one_mem, rfl, rfl⟩
      have hnt' : ∃ u v : C, u ≠ v ∧ ¬ R u v :=
        ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, fun h ↦ hab₂ (congrArg Subtype.val h),
          fun ⟨σ, hσ, h1, h2⟩ ↦ hno_orb σ hσ h1 h2⟩
      -- `R` is biregular because `F_Γ` acts transitively on `C` as automorphisms of `R`.
      have hC_inv : ∀ σ ∈ F_Γ, ∀ γ : Γ, γ ∈ C → σ γ ∈ C := by
        intro σ hσ γ hγ
        obtain ⟨τ, hτ, rfl⟩ := (mem_filter.mp hγ).2
        exact mem_filter.mpr ⟨mem_univ _, σ * τ, F_Γ.mul_mem hσ hτ, rfl⟩
      have hR_aut : ∀ σ (hσ : σ ∈ F_Γ), ∀ u v : C,
          R ⟨σ u.1, hC_inv σ hσ u.1 u.2⟩ ⟨σ v.1, hC_inv σ hσ v.1 v.2⟩ ↔ R u v := by
        intro σ hσ u v
        constructor
        · rintro ⟨τ, hτ, h1, h2⟩
          exact ⟨σ⁻¹ * τ, F_Γ.mul_mem (F_Γ.inv_mem hσ) hτ,
            by simp [h1], by simp [h2]⟩
        · rintro ⟨τ, hτ, h1, h2⟩
          exact ⟨σ * τ, F_Γ.mul_mem hσ hτ, by simp [h1], by simp [h2]⟩
      have hout : ∀ u₁ u₂ : C,
          #(univ.filter fun v : C ↦ R u₁ v) = #(univ.filter fun v : C ↦ R u₂ v) := by
        intro u₁ u₂
        obtain ⟨σ, hσ, hσ_eq⟩ := hC_trans u₁.1 u₁.2 u₂.1 u₂.2
        refine Finset.card_bij (fun v _ ↦ ⟨σ v.1, hC_inv σ hσ v.1 v.2⟩) ?_ ?_ ?_
        · intro v hv
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          have hu₂ : u₂ = ⟨σ u₁.1, hC_inv σ hσ u₁.1 u₁.2⟩ := Subtype.ext hσ_eq.symm
          rw [hu₂]
          exact (hR_aut σ hσ u₁ v).mpr hv
        · intro v₁ _ v₂ _ h; exact Subtype.ext (σ.injective (congrArg Subtype.val h))
        · intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          have hvC : σ⁻¹ w.1 ∈ C := hC_inv σ⁻¹ (F_Γ.inv_mem hσ) w.1 w.2
          refine ⟨⟨σ⁻¹ w.1, hvC⟩, ?_, Subtype.ext (by simp)⟩
          simp only [mem_filter, mem_univ, true_and]
          have hu₂ : u₂ = ⟨σ u₁.1, hC_inv σ hσ u₁.1 u₁.2⟩ := Subtype.ext hσ_eq.symm
          have hw' : w = ⟨σ (σ⁻¹ w.1), hC_inv σ hσ (σ⁻¹ w.1) hvC⟩ := Subtype.ext (by simp)
          rw [hu₂, hw'] at hw
          exact (hR_aut σ hσ u₁ ⟨σ⁻¹ w.1, hvC⟩).mp hw
      have hin : ∀ v₁ v₂ : C,
          #(univ.filter fun u : C ↦ R u v₁) = #(univ.filter fun u : C ↦ R u v₂) := by
        intro v₁ v₂
        obtain ⟨σ, hσ, hσ_eq⟩ := hC_trans v₁.1 v₁.2 v₂.1 v₂.2
        refine Finset.card_bij (fun u _ ↦ ⟨σ u.1, hC_inv σ hσ u.1 u.2⟩) ?_ ?_ ?_
        · intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          have hv₂ : v₂ = ⟨σ v₁.1, hC_inv σ hσ v₁.1 v₁.2⟩ := Subtype.ext hσ_eq.symm
          rw [hv₂]
          exact (hR_aut σ hσ u v₁).mpr hu
        · intro u₁ _ u₂ _ h; exact Subtype.ext (σ.injective (congrArg Subtype.val h))
        · intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          have huC : σ⁻¹ w.1 ∈ C := hC_inv σ⁻¹ (F_Γ.inv_mem hσ) w.1 w.2
          refine ⟨⟨σ⁻¹ w.1, huC⟩, ?_, Subtype.ext (by simp)⟩
          simp only [mem_filter, mem_univ, true_and]
          have hv₂ : v₂ = ⟨σ v₁.1, hC_inv σ hσ v₁.1 v₁.2⟩ := Subtype.ext hσ_eq.symm
          have hw' : w = ⟨σ (σ⁻¹ w.1), hC_inv σ hσ (σ⁻¹ w.1) huC⟩ := Subtype.ext (by simp)
          rw [hv₂, hw'] at hw
          exact (hR_aut σ hσ ⟨σ⁻¹ w.1, huC⟩ v₁).mp hw
      have hC_ge7 : 7 ≤ Fintype.card C := by
        rw [Fintype.card_coe]; omega
      have hnt_aut : digraphAut R ≠ ⊤ := by
        intro htop
        -- Construct a permutation of `C` sending `u₁ ↦ u₂` and `v₁ ↦ v₂`.
        let u₁ : C := ⟨a₁, ha₁⟩
        let v₁ : C := ⟨b₁, hb₁⟩
        let u₂ : C := ⟨a₂, ha₂⟩
        let v₂ : C := ⟨b₂, hb₂⟩
        have huv₁ : u₁ ≠ v₁ := fun h ↦ hab₁ (congrArg Subtype.val h)
        have huv₂ : u₂ ≠ v₂ := fun h ↦ hab₂ (congrArg Subtype.val h)
        let σ₁ : Perm C := swap u₁ u₂
        let σ : Perm C := swap (σ₁ v₁) v₂ * σ₁
        have hσ_u : σ u₁ = u₂ := by
          simp only [σ, Perm.mul_apply, σ₁, swap_apply_left]
          have h1 : swap u₁ u₂ v₁ ≠ u₂ := fun h ↦ huv₁ (by
            have := congrArg (swap u₁ u₂) h; simpa using this.symm)
          exact swap_apply_of_ne_of_ne h1.symm huv₂
        have hσ_v : σ v₁ = v₂ := by
          simp only [σ, Perm.mul_apply, swap_apply_left]
        have hmem : σ ∈ digraphAut R := htop ▸ Subgroup.mem_top σ
        have hiff := (mem_digraphAut.mp hmem u₁ v₁)
        rw [hσ_u, hσ_v] at hiff
        have hR1 : R u₁ v₁ := ⟨1, F_Γ.one_mem, rfl, rfl⟩
        have hR2 : ¬ R u₂ v₂ := fun ⟨τ, hτ, h1, h2⟩ ↦ hno_orb τ hτ h1 h2
        exact hR2 (hiff.mpr hR1)
      refine ⟨C, hC_inv_iff, R, hC_big, hirrefl, hR_aut, fun T hT ↦ ?_⟩
      exact cor_reg_defect (E := R) hirrefl
        ((isBiregular_iff (E := R)).mpr
          ⟨#(univ.filter fun v : C ↦ R ⟨a₁, ha₁⟩ v),
            #(univ.filter fun u : C ↦ R u ⟨a₁, ha₁⟩),
            fun u ↦ (hout u ⟨a₁, ha₁⟩), fun v ↦ (hin v ⟨a₁, ha₁⟩)⟩)
        hnt_aut (by omega) (by omega) hT
  · -- Case 2a: `5 * #D < 4 * |Γ|` AND every orbit has `5 * #(orb γ) ≤ 4 * |Γ|`!
    right; left
    push Not at hD_big hdom_orb
    let rel : Γ → Γ → Prop := fun γ₁ γ₂ ↦
      if γ₁ ∈ D then γ₂ ∈ D else (γ₂ ∉ D ∧ ∃ σ ∈ F_Γ, σ γ₁ = γ₂)
    have hrel_eqv : Equivalence rel := by
      refine ⟨?_, ?_, ?_⟩
      · intro γ; simp only [rel]; by_cases hγ : γ ∈ D
        · simp [hγ]
        · simp only [hγ, ↓reduceIte]; exact ⟨not_false, 1, F_Γ.one_mem, rfl⟩
      · intro γ₁ γ₂ h; simp only [rel] at h ⊢
        by_cases h1 : γ₁ ∈ D
        · simp only [h1, ↓reduceIte] at h; simp [h, h1]
        · simp only [h1, ↓reduceIte] at h
          rcases h with ⟨h2, σ, hσ, rfl⟩
          simp only [h2, ↓reduceIte]
          exact ⟨h1, σ⁻¹, F_Γ.inv_mem hσ, by simp⟩
      · intro γ₁ γ₂ γ₃ h12 h23; simp only [rel] at h12 h23 ⊢
        by_cases h1 : γ₁ ∈ D
        · simp only [h1, ↓reduceIte] at h12 ⊢; simp only [h12, ↓reduceIte] at h23; exact h23
        · simp only [h1, ↓reduceIte] at h12 ⊢
          rcases h12 with ⟨h2, σ₁, hσ₁, rfl⟩
          simp only [h2, ↓reduceIte] at h23
          rcases h23 with ⟨h3, σ₂, hσ₂, rfl⟩
          exact ⟨h3, σ₂ * σ₁, F_Γ.mul_mem hσ₂ hσ₁, rfl⟩
    let P : ColoredPartition Γ Bool :=
      { color := fun γ ↦ decide (γ ∈ D)
        equiv := ⟨rel, hrel_eqv⟩
        color_eq_of_rel := fun {γ₁ γ₂} h ↦ by
          simp only [rel] at h
          by_cases h1 : γ₁ ∈ D
          · simp only [h1, ↓reduceIte] at h; simp [h1, h]
          · simp only [h1, ↓reduceIte] at h; simp [h1, h.1] }
    have hP_inv : P.IsInvariantUnder F_Γ := by
      rw [ColoredPartition.isInvariantUnder_iff]
      intro σ hσ
      have hD_inv : ∀ γ : Γ, σ γ ∈ D ↔ γ ∈ D := fun γ ↦ by
        simp only [D, mem_filter, mem_univ, true_and]
        constructor
        · intro h τ hτ
          simpa using h (σ * τ * σ⁻¹) (F_Γ.mul_mem (F_Γ.mul_mem hσ hτ) (F_Γ.inv_mem hσ))
        · intro h τ hτ
          have h1 : σ γ = γ := h σ hσ
          rw [h1]
          exact h τ hτ
      refine ⟨fun γ ↦ by simp [P, hD_inv], fun γ₁ γ₂ ↦ ?_⟩
      change rel γ₁ γ₂ ↔ rel (σ γ₁) (σ γ₂)
      simp only [rel, hD_inv]
      by_cases h1 : γ₁ ∈ D
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        constructor
        · rintro ⟨h2, τ, hτ, rfl⟩
          exact ⟨h2, σ * τ * σ⁻¹, F_Γ.mul_mem (F_Γ.mul_mem hσ hτ) (F_Γ.inv_mem hσ), by simp⟩
        · rintro ⟨h2, τ, hτ, hτ_eq⟩
          refine ⟨h2, σ⁻¹ * τ * σ, F_Γ.mul_mem (F_Γ.mul_mem (F_Γ.inv_mem hσ) hτ) hσ, ?_⟩
          simp [hτ_eq]
    refine ⟨Bool, inferInstance, P, inferInstance, hP_inv,
      (ColoredPartition.isAlphaPartition_iff P (4 / 5 : ℝ)).mpr
        ⟨(ColoredPartition.isAdmissible_iff P).mpr ?_, ?_⟩⟩
    · intro γ hγ_col
      by_cases hγD : γ ∈ D
      · have hblk : P.blockOf γ = P.colorClass (P.color γ) := by
          ext z
          rw [ColoredPartition.mem_blockOf, ColoredPartition.mem_colorClass]
          change rel γ z ↔ decide (z ∈ D) = decide (γ ∈ D)
          simp [rel, hγD]
        rw [hblk]; exact hγ_col
      · -- `γ ∉ D`, so some `σ ∈ F_Γ` moves `γ`: `σ γ ≠ γ` and `σ γ ∈ P.blockOf γ`.
        have hmov : ∃ σ ∈ F_Γ, σ γ ≠ γ := by
          by_contra hall; push Not at hall
          exact hγD (mem_filter.mpr ⟨mem_univ γ, hall⟩)
        obtain ⟨σ, hσ, hσne⟩ := hmov
        have hσγ_notD : σ γ ∉ D := by
          intro hD
          have hfix := (mem_filter.mp hD).2 σ⁻¹ (F_Γ.inv_mem hσ)
          simp at hfix
          exact hσne hfix.symm
        have hsub : ({γ, σ γ} : Finset Γ) ⊆ P.blockOf γ := by
          intro z hz
          rw [ColoredPartition.mem_blockOf]
          change rel γ z
          simp only [rel, hγD, ↓reduceIte]
          rcases mem_insert.mp hz with rfl | hz'
          · exact ⟨hγD, 1, F_Γ.one_mem, rfl⟩
          · rw [mem_singleton.mp hz']; exact ⟨hσγ_notD, σ, hσ, rfl⟩
        calc 2 = #({γ, σ γ} : Finset Γ) := (card_pair hσne.symm).symm
          _ ≤ #(P.blockOf γ) := card_le_card hsub
    · intro γ
      by_cases hγD : γ ∈ D
      · have hblk : P.blockOf γ = D := by
          ext z
          rw [ColoredPartition.mem_blockOf]
          change rel γ z ↔ z ∈ D
          simp [rel, hγD]
        rw [hblk]
        have h1 : (5 : ℝ) * (#D : ℝ) < (4 : ℝ) * (Fintype.card Γ : ℝ) := by exact_mod_cast hD_big
        linarith
      · have hblk_sub : P.blockOf γ ⊆ orb γ := by
          intro z hz
          rw [ColoredPartition.mem_blockOf] at hz
          change rel γ z at hz
          simp only [rel, hγD, ↓reduceIte] at hz
          exact mem_filter.mpr ⟨mem_univ z, hz.2⟩
        have hle : #(P.blockOf γ) ≤ #(orb γ) := card_le_card hblk_sub
        have h1 : 5 * #(P.blockOf γ) ≤ 4 * Fintype.card Γ := by
          have := hdom_orb γ; omega
        have h2 : (5 : ℝ) * (#(P.blockOf γ) : ℝ) ≤ (4 : ℝ) * (Fintype.card Γ : ℝ) := by
          exact_mod_cast h1
        linarith

end Papers.arxiv_1512_03547

