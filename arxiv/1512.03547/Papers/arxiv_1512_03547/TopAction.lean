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
public import Papers.arxiv_1512_03547.Quotients
import Papers.arxiv_1512_03547.Unaffected
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 9: Verification of Top Action

Section 9 (`main.tex:5266–5469`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `strAct`, `StringIso`, `StringAut`, `stringIso_eq_leftCoset`: left action of `G` on strings
  `Ω → A`, the isomorphism set `Iso_G(x, y)`, and the automorphism subgroup `Aut_G(x)`.
- `prop_lifting`: Proposition `prop:lifting` — reducing `φ⁻¹(τ) ∩ Iso_G(x, y)` to a single
  `Iso_N(x, τ'⁻¹ • y)` instance for `N = ker φ`.
- `prop_topaction`: Proposition `prop:topaction` (TopAction1) — `φ(Iso_G(x, y)) = H` iff every
  element of `insert 1 S` lifts to `Iso_G(x, y)` (for any generating set `S` of `H`).
- `cor_topaction`: Corollary `cor:topaction` (TopAction2) — for transitive `G` and giant
  representation `φ : G →* Sym(m)` with `9 ≤ m` and `Nat.card Ω < 2 ^ (m - 2)`, `ker φ` is
  intransitive with all orbits of equal size `d` satisfying `d * m ≤ Nat.card Ω`.
- `cor_topaction_aut`: Corollary `cor:topaction-aut` (TopAction3) — characterization of when
  `Iso_G(x, y)` is nonempty and `φ(Aut_G(x)) ≥ Alt(m)` via giant cosets in `φ(Iso_G(x, y))`.
-/

public section

open Equiv Equiv.Perm MulAction

namespace Papers.arxiv_1512_03547

universe u v

/-! ### String Isomorphism and Automorphism Groups -/

/-- Left action of `G` on strings `x : Ω → A` given by `(strAct g x) ω = x (g⁻¹ • ω)`. -/
def strAct {G Ω A : Type*} [Group G] [MulAction G Ω] (g : G) (x : Ω → A) : Ω → A :=
  fun ω ↦ x (g⁻¹ • ω)

theorem strAct_apply {G Ω A : Type*} [Group G] [MulAction G Ω] (g : G) (x : Ω → A) (ω : Ω) :
    strAct g x ω = x (g⁻¹ • ω) := by rfl

theorem strAct_one {G Ω A : Type*} [Group G] [MulAction G Ω] (x : Ω → A) :
    strAct (1 : G) x = x := by
  ext ω
  simp [strAct]

theorem strAct_mul {G Ω A : Type*} [Group G] [MulAction G Ω] (g₁ g₂ : G) (x : Ω → A) :
    strAct (g₁ * g₂) x = strAct g₁ (strAct g₂ x) := by
  ext ω
  simp [strAct, mul_smul]

/-- The set `Iso_G(x, y)` of elements `g ∈ G` carrying string `x` to string `y`. -/
def StringIso {G Ω A : Type*} [Group G] [MulAction G Ω] (x y : Ω → A) : Set G :=
  {g : G | strAct g x = y}

theorem mem_stringIso_iff {G Ω A : Type*} [Group G] [MulAction G Ω] {x y : Ω → A} {g : G} :
    g ∈ StringIso (G := G) x y ↔ strAct g x = y := Iff.rfl

/-- The automorphism subgroup `Aut_G(x) = Iso_G(x, x) ≤ G` of a string `x : Ω → A`. -/
def StringAut {G Ω A : Type*} [Group G] [MulAction G Ω] (x : Ω → A) : Subgroup G where
  carrier := {g : G | strAct g x = x}
  one_mem' := strAct_one x
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [strAct_mul, hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    calc strAct a⁻¹ x = strAct a⁻¹ (strAct a x) := by rw [ha]
      _ = strAct (a⁻¹ * a) x := (strAct_mul a⁻¹ a x).symm
      _ = x := by rw [inv_mul_cancel, strAct_one]

theorem mem_stringAut_iff {G Ω A : Type*} [Group G] [MulAction G Ω] {x : Ω → A} {g : G} :
    g ∈ StringAut (G := G) x ↔ strAct g x = x := Iff.rfl

/-- If `σ ∈ Iso_G(x, y)`, then `Iso_G(x, y)` is the left coset `σ · Aut_G(x)`. -/
theorem stringIso_eq_leftCoset {G Ω A : Type*} [Group G] [MulAction G Ω] {x y : Ω → A} {σ : G}
    (hσ : σ ∈ StringIso (G := G) x y) :
    StringIso (G := G) x y = (fun h : G ↦ σ * h) '' (StringAut (G := G) x : Set G) := by
  ext g
  simp only [mem_stringIso_iff, Set.mem_image, SetLike.mem_coe, mem_stringAut_iff]
  constructor
  · intro hg
    refine ⟨σ⁻¹ * g, ?_, by group⟩
    rw [strAct_mul, hg, ← hσ, ← strAct_mul, inv_mul_cancel, strAct_one]
  · rintro ⟨h, hh, rfl⟩
    rw [strAct_mul, hh, hσ]

/-! ### Proposition `prop:lifting` -/

/-- **Proposition `prop:lifting` (Lifting).** Let `φ : G →* H` be a homomorphism with kernel
`N = φ.ker`, and let `x, y : Ω → A` be strings and `τ ∈ H`.
1. If `τ ∉ φ.range`, then `φ⁻¹({τ}) ∩ Iso_G(x, y) = ∅`.
2. If `σ ∈ G` satisfies `φ σ = τ`, then `φ⁻¹({τ}) ∩ Iso_G(x, y)` is the image of
   `Iso_N(x, σ⁻¹ • y)` under `n ↦ σ * n`. -/
theorem prop_lifting {G H Ω A : Type*} [Group G] [Group H] [MulAction G Ω]
    (φ : G →* H) (x y : Ω → A) (τ : H) :
    (τ ∉ φ.range → φ ⁻¹' {τ} ∩ StringIso (G := G) x y = ∅) ∧
    (∀ σ : G, φ σ = τ →
      φ ⁻¹' {τ} ∩ StringIso (G := G) x y =
        (fun n : φ.ker ↦ σ * n.1) '' StringIso (G := φ.ker) x (strAct σ⁻¹ y)) := by
  refine ⟨fun hnot ↦ ?_, fun σ hσ ↦ ?_⟩
  · ext g
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hφg _
    exact hnot ⟨g, hφg⟩
  · ext g
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_stringIso_iff,
      Set.mem_image]
    constructor
    · rintro ⟨hφg, hgx⟩
      have hker : σ⁻¹ * g ∈ φ.ker := by
        change φ (σ⁻¹ * g) = 1
        rw [map_mul, map_inv, hσ, hφg, inv_mul_cancel]
      refine ⟨⟨σ⁻¹ * g, hker⟩, ?_, by group⟩
      change strAct (σ⁻¹ * g) x = strAct σ⁻¹ y
      rw [strAct_mul, hgx]
    · rintro ⟨n, hn, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [map_mul, hσ, show φ n.1 = 1 from n.2, mul_one]
      · have hn' : strAct n.1 x = strAct σ⁻¹ y := hn
        rw [strAct_mul, hn', ← strAct_mul, mul_inv_cancel, strAct_one]

/-! ### Proposition `prop:topaction` (TopAction1) -/

/-- **Proposition `prop:topaction` (TopAction1).** Let `φ : G →* H` be a homomorphism and
`S ⊆ H` a generating set of `H` (`Subgroup.closure S = ⊤`). Then `φ` maps `Iso_G(x, y)` onto `H`
if and only if every `τ ∈ insert 1 S` lifts to an element of `Iso_G(x, y)`. -/
theorem prop_topaction {G H Ω A : Type*} [Group G] [Group H] [MulAction G Ω]
    (φ : G →* H) {S : Set H} (hS : Subgroup.closure S = ⊤) (x y : Ω → A) :
    φ '' StringIso (G := G) x y = Set.univ ↔
      ∀ τ ∈ insert (1 : H) S, (φ ⁻¹' {τ} ∩ StringIso (G := G) x y).Nonempty := by
  constructor
  · intro hsurj τ _
    have hmem : τ ∈ φ '' StringIso (G := G) x y := hsurj.symm ▸ Set.mem_univ τ
    obtain ⟨g, hg, hφg⟩ := hmem
    exact ⟨g, hφg, hg⟩
  · intro hlift
    obtain ⟨g₀, hφg₀, hg₀⟩ := hlift 1 (Set.mem_insert 1 S)
    have hφg₀' : φ g₀ = 1 := hφg₀
    -- Show `S ⊆ (StringAut G x).map φ`, hence `(StringAut G x).map φ = ⊤`.
    have hSle : S ≤ ((StringAut (G := G) x).map φ : Set H) := by
      intro s hs
      obtain ⟨g, hφg, hg⟩ := hlift s (Set.mem_insert_of_mem 1 hs)
      have hφg' : φ g = s := hφg
      refine ⟨g₀⁻¹ * g, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_stringAut_iff, strAct_mul, mem_stringIso_iff.mp hg,
          ← mem_stringIso_iff.mp hg₀, ← strAct_mul, inv_mul_cancel, strAct_one]
      · rw [map_mul, map_inv, hφg₀', inv_one, one_mul, hφg']
    have hAutTop : (StringAut (G := G) x).map φ = ⊤ :=
      le_antisymm le_top (hS ▸ (Subgroup.closure_le _).mpr hSle)
    ext h
    simp only [Set.mem_univ, iff_true, Set.mem_image]
    obtain ⟨a, ha, hφa⟩ : h ∈ (StringAut (G := G) x).map φ := hAutTop ▸ Subgroup.mem_top h
    refine ⟨g₀ * a, ?_, ?_⟩
    · rw [stringIso_eq_leftCoset hg₀]
      exact ⟨a, ha, rfl⟩
    · rw [map_mul, hφg₀', one_mul, hφa]

/-! ### Corollaries `cor:topaction` (TopAction2) and `cor:topaction-aut` (TopAction3) -/

/-- **Corollary `cor:topaction` (TopAction2 — algebraic characterization and orbit bound).**
Let `G` be a finite group acting faithfully and transitively on a finite set `Ω`, and let
`φ : G →* Sym(m)` be a giant representation with `9 ≤ m` and `Nat.card Ω < 2 ^ (m - 2)`. Then:
1. Every element of `Ω` is affected by `φ`.
2. All `ker φ`-orbits on `Ω` have the same size `d`, with `d * m ≤ Nat.card Ω` and
   `orbit φ.ker x ≠ Set.univ`.
3. For any strings `x, y : Ω → A` and any generating set `S ⊆ Alt(m)` of `Alt(m)`,
   `φ '' StringIso G x y` contains a giant coset `τ · Alt(m)` (for some `τ ∈ φ.range`)
   if and only if there exists `g₀ : G` such that every `s ∈ insert 1 S` lifts to an
   isomorphism in `φ⁻¹(φ g₀ * s) ∩ StringIso G x y`. -/
theorem cor_topaction {G : Type u} {Ω : Type v} {A : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Finite Ω] [IsPretransitive G Ω]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    {m : ℕ} (hm : 9 ≤ m)
    (hcard : Nat.card Ω < 2 ^ (m - 2)) (φ : G →* Perm (Fin m)) (hgiant : IsGiantRep φ)
    (x y : Ω → A) (S : Set (Perm (Fin m))) (hS : Subgroup.closure S = alternatingGroup (Fin m)) :
    (∀ a : Ω, IsAffected φ a) ∧
    (∀ a b : Ω, (orbit φ.ker b).ncard = (orbit φ.ker a).ncard) ∧
    (∀ a : Ω, (orbit φ.ker a).ncard * m ≤ Nat.card Ω ∧ orbit φ.ker a ≠ Set.univ) ∧
    ((∃ τ : Perm (Fin m), ∀ σ ∈ alternatingGroup (Fin m),
        τ * σ ∈ φ '' StringIso (G := G) x y) ↔
      ∃ g₀ : G, ∀ s ∈ insert (1 : Perm (Fin m)) S,
        ∃ g ∈ StringIso (G := G) x y, φ g = φ g₀ * s) := by
  have haff : ∀ x : Ω, IsAffected φ x := by
    intro x
    rw [isAffected_iff]
    intro hle
    -- Restrict to `G₁ = φ⁻¹(Alt(m))` and `φ₁ : G₁ →* Alt(m)` (Wait: `G₁` may be intransitive, so
    -- apply `lem_proper1` to `G₁`!).
    let G₁ : Subgroup G := (alternatingGroup (Fin m)).comap φ
    let φ₁ : G₁ →* alternatingGroup (Fin m) :=
      { toFun := fun g ↦ ⟨φ g.1, g.2⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun a b ↦ Subtype.ext (map_mul φ a.1 b.1) }
    have hφ₁_surj : Function.Surjective φ₁ := fun y ↦ by
      obtain ⟨g, hg⟩ : (y : Perm (Fin m)) ∈ φ.range := (isGiantRep_iff.mp hgiant) y.2
      exact ⟨⟨g, by change φ g ∈ alternatingGroup (Fin m); rw [hg]; exact y.2⟩, Subtype.ext hg⟩
    have horb₁ : ∀ y : Ω, Nat.card (orbit G₁ y) < 2 ^ (m - 2) := fun y ↦
      lt_of_le_of_lt (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) hcard
    have : FaithfulSMul G₁ Ω := ⟨fun h ↦ Subtype.ext (eq_of_smul_eq_smul h)⟩
    obtain ⟨y, hy⟩ := lem_proper1 hOS hSchreier hGL hm horb₁ φ₁ hφ₁_surj
    apply hy
    -- By transitivity of `G`, `y = g • x` for some `g ∈ G`, so `y` is also unaffected!
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    refine le_antisymm le_top fun σ _ ↦ ?_
    have hconj : (φ g)⁻¹ * σ.1 * φ g ∈ alternatingGroup (Fin m) := by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, mem_alternatingGroup.mp σ.2]
      simp
    obtain ⟨h, hh, hφh⟩ := hle hconj
    have hmemG₁ : g * h * g⁻¹ ∈ G₁ := by
      change φ (g * h * g⁻¹) ∈ alternatingGroup (Fin m)
      rw [map_mul, map_mul, map_inv, hφh]
      have : φ g * ((φ g)⁻¹ * σ.1 * φ g) * (φ g)⁻¹ = σ.1 := by group
      rw [this]
      exact σ.2
    refine ⟨⟨g * h * g⁻¹, hmemG₁⟩, ?_, Subtype.ext ?_⟩
    · change (g * h * g⁻¹) • (g • x) = g • x
      have hh' : h • x = x := hh
      calc (g * h * g⁻¹) • (g • x) = g • (h • (g⁻¹ • (g • x))) := by simp [mul_smul]
        _ = g • (h • x) := by rw [inv_smul_smul]
        _ = g • x := by rw [hh']
    · change φ (g * h * g⁻¹) = σ.1
      rw [map_mul, map_mul, map_inv, hφh]
      group
  refine ⟨haff, fun a b ↦ ?_, fun a ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := exists_smul_eq G a b
    rw [orbit_normal_smul φ.ker g a]
    exact Set.ncard_image_of_injective _ (MulAction.injective g)
  · have horb_univ : orbit G a = Set.univ := by
      ext b; simp only [Set.mem_univ, iff_true]; exact exists_smul_eq G a b
    have ⟨hle, hne⟩ := cor_affected φ hgiant (by omega)
      (horb_univ ▸ Set.finite_univ) (haff a) (mem_orbit_self a)
    rw [horb_univ] at hle hne
    have hncard : (Set.univ : Set Ω).ncard = Nat.card Ω := Set.ncard_univ Ω
    rw [hncard] at hle
    exact ⟨hle, hne⟩
  · constructor
    · rintro ⟨τ, hτ⟩
      obtain ⟨g₀, hg₀, hφg₀⟩ := hτ 1 (one_mem _)
      rw [mul_one] at hφg₀
      refine ⟨g₀, fun s hs ↦ ?_⟩
      have hs_alt : s ∈ alternatingGroup (Fin m) := by
        rcases hs with rfl | hsS
        · exact one_mem _
        · rw [← hS]; exact Subgroup.subset_closure hsS
      obtain ⟨g, hg, hφg⟩ := hτ s hs_alt
      exact ⟨g, hg, by rw [hφg, hφg₀]⟩
    · rintro ⟨g₀, hlift⟩
      obtain ⟨g₁, hg₁, hφg₁⟩ := hlift 1 (Set.mem_insert 1 S)
      rw [mul_one] at hφg₁
      have hSle : S ≤ ((StringAut (G := G) x).map φ : Set (Perm (Fin m))) := by
        intro s hs
        obtain ⟨g, hg, hφg⟩ := hlift s (Set.mem_insert_of_mem 1 hs)
        refine ⟨g₁⁻¹ * g, ?_, ?_⟩
        · rw [SetLike.mem_coe, mem_stringAut_iff, strAct_mul, mem_stringIso_iff.mp hg,
            ← mem_stringIso_iff.mp hg₁, ← strAct_mul, inv_mul_cancel, strAct_one]
        · rw [map_mul, map_inv, hφg₁, hφg]; group
      have halt_le : alternatingGroup (Fin m) ≤ (StringAut (G := G) x).map φ := by
        rw [← hS]; exact (Subgroup.closure_le _).mpr hSle
      refine ⟨φ g₁, fun σ hσ ↦ ?_⟩
      obtain ⟨a, ha, hφa⟩ := halt_le hσ
      refine ⟨g₁ * a, ?_, by rw [map_mul, hφa]⟩
      rw [stringIso_eq_leftCoset hg₁]
      exact ⟨a, ha, rfl⟩

/-- **Corollary `cor:topaction-aut` (TopAction3).** Let `φ : G →* Sym(m)` be a homomorphism and
`x, y : Ω → A` strings. Then `Iso_G(x, y)` is nonempty and `φ(Aut_G(x)) ≥ Alt(m)` if and only if
`φ(Iso_G(x, y))` contains a giant coset `τ · Alt(m)` for some `τ : Perm (Fin m)`. -/
theorem cor_topaction_aut {G Ω A : Type*} [Group G] [MulAction G Ω] {m : ℕ}
    (φ : G →* Perm (Fin m)) (x y : Ω → A) :
    ((StringIso (G := G) x y).Nonempty ∧
      alternatingGroup (Fin m) ≤ (StringAut (G := G) x).map φ) ↔
    ∃ τ : Perm (Fin m), ∀ σ ∈ alternatingGroup (Fin m),
      τ * σ ∈ φ '' StringIso (G := G) x y := by
  constructor
  · rintro ⟨⟨g₀, hg₀⟩, hAut⟩
    refine ⟨φ g₀, fun σ hσ ↦ ?_⟩
    obtain ⟨a, ha, hφa⟩ := hAut hσ
    refine ⟨g₀ * a, ?_, by rw [map_mul, hφa]⟩
    rw [stringIso_eq_leftCoset hg₀]
    exact ⟨a, ha, rfl⟩
  · rintro ⟨τ, hτ⟩
    have h1 : τ * 1 ∈ φ '' StringIso (G := G) x y := hτ 1 (one_mem _)
    rw [mul_one] at h1
    obtain ⟨g₀, hg₀, hφg₀⟩ := h1
    refine ⟨⟨g₀, hg₀⟩, fun σ hσ ↦ ?_⟩
    obtain ⟨g, hg, hφg⟩ := hτ σ hσ
    refine ⟨g₀⁻¹ * g, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_stringAut_iff, strAct_mul, mem_stringIso_iff.mp hg,
        ← mem_stringIso_iff.mp hg₀, ← strAct_mul, inv_mul_cancel, strAct_one]
    · rw [map_mul, map_inv, hφg₀, hφg]
      group

end Papers.arxiv_1512_03547
