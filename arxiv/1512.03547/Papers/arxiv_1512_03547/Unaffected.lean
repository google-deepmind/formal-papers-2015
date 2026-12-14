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
import Papers.arxiv_1512_03547.PrimitiveTopQuotient
import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Linarith

/-!
# Section 8.3: The Unaffected Stabilizer Theorem

Section 8.3 (`main.tex:4872–5012`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `lem_proper`: Lemma `lem:proper` — if `G` acts faithfully and transitively on finite `Ω` and
  `φ : G →* Alt(k)` is surjective with `9 ≤ k` and `Nat.card Ω < 2 ^ (k - 2)`, then
  `φ(G_x) ≠ ⊤` for every `x ∈ Ω`.
- `lem_proper1`: Lemma `lem:proper1` — extension of `lem_proper` to intransitive groups under
  `∀ x, Nat.card (orbit G x) < 2 ^ (k - 2)`: some `x ∈ Ω` has `φ(G_x) ≠ ⊤`.
- `thm_unaffected`: Theorem `thm:unaffected` (Unaffected Stabilizer Theorem) — for a giant
  representation `φ : G →* Sym(k)` with `9 ≤ k` and all `G`-orbits of size `< 2 ^ (k - 2)`,
  the pointwise stabilizer `G_(D)` of the unaffected set `D = {x | ¬ IsAffected φ x}` still maps
  onto `Alt(k)` (`Alt(k) ≤ φ(G_(D))`).
-/

public section

open Equiv Equiv.Perm MulAction

namespace Papers.arxiv_1512_03547

universe u v

private lemma natCard_alternatingGroup' {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 := by
  have h1 := Subgroup.card_mul_index (alternatingGroup (Fin k))
  have hidx : (alternatingGroup (Fin k)).index = 2 := by
    have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    exact alternatingGroup.index_eq_two
  rw [hidx, Nat.card_eq_fintype_card (α := Perm (Fin k)), Fintype.card_perm, Fintype.card_fin] at h1
  omega

private lemma two_pow_sub_two_lt_half_factorial' {k : ℕ} (hk : 9 ≤ k) :
    2 ^ (k - 2) < k.factorial / 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [hsub, pow_succ, Nat.factorial_succ]
    have heven : 2 ∣ m.factorial := Nat.dvd_factorial (by decide) (by omega)
    obtain ⟨q, hq⟩ := heven
    rw [hq] at ih ⊢
    have hdiv1 : (2 * q) / 2 = q := Nat.mul_div_right q (by decide)
    have hdiv2 : ((m + 1) * (2 * q)) / 2 = (m + 1) * q := by
      rw [show (m + 1) * (2 * q) = 2 * ((m + 1) * q) by ring]
      exact Nat.mul_div_right _ (by decide)
    rw [hdiv1] at ih
    rw [hdiv2]
    nlinarith

private lemma alternating_nonabelian {k : ℕ} (hk : 5 ≤ k) :
    ∃ a b : alternatingGroup (Fin k), a * b ≠ b * a := by
  let a : alternatingGroup (Fin k) :=
    ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩, by
      rw [mem_alternatingGroup, map_mul,
        sign_swap (by intro h; simp [Fin.ext_iff] at h),
        sign_swap (by intro h; simp [Fin.ext_iff] at h)]
      decide⟩
  let b : alternatingGroup (Fin k) :=
    ⟨Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩, by
      rw [mem_alternatingGroup, map_mul,
        sign_swap (by intro h; simp [Fin.ext_iff] at h),
        sign_swap (by intro h; simp [Fin.ext_iff] at h)]
      decide⟩
  refine ⟨a, b, fun h ↦ ?_⟩
  have h0 := congrArg (fun σ : alternatingGroup (Fin k) ↦ (σ.1 ⟨0, by omega⟩).val) h
  simp [a, b, Perm.mul_apply, Equiv.swap_apply_def] at h0

private lemma fixingSubgroup_normal_of_smul_invariant {G Ω : Type*} [Group G] [MulAction G Ω]
    {S : Set Ω} (hS : ∀ (g : G) (x : Ω), x ∈ S → g • x ∈ S) :
    (fixingSubgroup G S).Normal := by
  constructor
  intro a ha g
  rw [mem_fixingSubgroup_iff] at ha ⊢
  intro x hx
  have hgx : g⁻¹ • x ∈ S := hS g⁻¹ x hx
  calc (g * a * g⁻¹) • x = g • (a • (g⁻¹ • x)) := by simp [mul_smul]
    _ = g • (g⁻¹ • x) := by rw [ha (g⁻¹ • x) hgx]
    _ = x := smul_inv_smul g x

private lemma isPreprimitive_quotient_of_isCoatom {G : Type*} [Group G]
    {M : Subgroup G} (hM : IsCoatom M) : IsPreprimitive G (G ⧸ M) := by
  have : Nontrivial (G ⧸ M) := by
    have hex : ∃ g : G, g ∉ M := by
      by_contra hall
      push Not at hall
      exact hM.1 (le_antisymm le_top fun g _ ↦ hall g)
    obtain ⟨g, hg⟩ := hex
    refine ⟨⟨QuotientGroup.mk g, QuotientGroup.mk 1, fun h ↦ hg ?_⟩⟩
    rw [QuotientGroup.eq] at h
    simpa using M.inv_mem h
  rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer (G := G)
    (QuotientGroup.mk 1 : G ⧸ M)]
  refine ⟨inferInstance, ?_⟩
  have hstab : stabilizer G (QuotientGroup.mk 1 : G ⧸ M) = M := by
    ext h
    simp only [mem_stabilizer_iff]
    change (QuotientGroup.mk (h * 1) : G ⧸ M) = QuotientGroup.mk 1 ↔ h ∈ M
    rw [mul_one, QuotientGroup.eq]
    simp
  rwa [hstab]

private lemma exists_isCoatom_of_ne_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H ≠ ⊤) : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  have hex : ∃ n, ∃ M : Subgroup G, M ≠ ⊤ ∧ H ≤ M ∧ Nat.card G - Nat.card M = n :=
    ⟨Nat.card G - Nat.card H, H, hH, le_rfl, rfl⟩
  classical
  let n := Nat.find hex
  obtain ⟨M, hMne, hHM, hMcard⟩ := Nat.find_spec hex
  refine ⟨M, ⟨hMne, fun K hMK ↦ ?_⟩, hHM⟩
  by_contra hKne
  have hMlt : Nat.card M < Nat.card K := by
    have hle : Nat.card M ≤ Nat.card K :=
      Nat.card_le_card_of_injective
        (Subgroup.inclusion hMK.le) (Subgroup.inclusion_injective hMK.le)
    refine lt_of_le_of_ne hle fun heq ↦ hMK.ne ?_
    have : Fintype M := Fintype.ofFinite M
    have : Fintype K := Fintype.ofFinite K
    have hbij : Function.Bijective (Subgroup.inclusion hMK.le) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨Subgroup.inclusion_injective hMK.le, by simpa [Nat.card_eq_fintype_card] using heq⟩
    exact le_antisymm hMK.le fun k hk ↦ by
      obtain ⟨m, hm⟩ := hbij.2 ⟨k, hk⟩
      have hmk : (m : G) = k := congrArg Subtype.val hm
      exact hmk ▸ m.2
  have hKleG : Nat.card K ≤ Nat.card G :=
    Nat.card_le_card_of_injective K.subtype Subtype.val_injective
  have hmin : n ≤ Nat.card G - Nat.card K :=
    Nat.find_min' hex ⟨K, hKne, hHM.trans hMK.le, rfl⟩
  have hMcard' : Nat.card G - Nat.card M = n := hMcard
  omega

/-- Auxiliary strong-induction form of Lemma `lem:proper`. -/
private lemma lem_proper_aux (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u})
    (hGL : AltInvolvementGLHyp) : ∀ (m : ℕ) {G : Type u} {Ω : Type v}
    [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] [IsPretransitive G Ω]
    {k : ℕ}, Nat.card G = m → 9 ≤ k → Nat.card Ω < 2 ^ (k - 2) →
    ∀ (φ : G →* alternatingGroup (Fin k)), Function.Surjective φ →
    ∀ x : Ω, (stabilizer G x).map φ ≠ ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G Ω _ _ _ _ _ _ k hGcard hk hΩcard φ hφ x hstab_top
    have : IsSimpleGroup (alternatingGroup (Fin k)) :=
      alternatingGroup.isSimpleGroup (by simp; omega)
    have hnonab := alternating_nonabelian (k := k) (by omega)
    have hGx_ne : stabilizer G x ≠ ⊤ := by
      intro htop
      have : Subsingleton Ω := ⟨fun y z ↦ by
        obtain ⟨g, rfl⟩ := exists_smul_eq G x y
        obtain ⟨h, rfl⟩ := exists_smul_eq G x z
        have hg : g • x = x := mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top g)
        have hh : h • x = x := mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top h)
        rw [hg, hh]⟩
      have : Subsingleton G :=
        ⟨fun _ _ ↦ eq_of_smul_eq_smul (α := Ω) fun _ ↦ Subsingleton.elim _ _⟩
      have : Subsingleton (alternatingGroup (Fin k)) := hφ.subsingleton
      obtain ⟨a, b, hab⟩ := hnonab
      exact hab (Subsingleton.elim _ _)
    obtain ⟨M, hM, hGxM⟩ := exists_isCoatom_of_ne_top hGx_ne
    let K : Subgroup G := fixingSubgroup G (Set.univ : Set (G ⧸ M))
    have hKnorm : K.Normal := fixingSubgroup_normal_of_smul_invariant fun _ _ _ ↦ trivial
    have hKM : K ≤ M := fun g hg ↦ by
      rw [mem_fixingSubgroup_iff] at hg
      have h1 : g • (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk 1 := hg _ trivial
      change (QuotientGroup.mk (g * 1) : G ⧸ M) = QuotientGroup.mk 1 at h1
      rw [mul_one, QuotientGroup.eq] at h1
      simpa using M.inv_mem h1
    have hKmap_norm : (K.map φ).Normal := hKnorm.map φ hφ
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.map φ) with hKbot | hKtop
    · have hKle : K ≤ φ.ker := fun g hg ↦
        Subgroup.mem_bot.mp (hKbot ▸ ⟨g, hg, rfl⟩)
      let ψ : G ⧸ K →* alternatingGroup (Fin k) := QuotientGroup.lift K φ hKle
      have hψ : Function.Surjective ψ := fun y ↦ by
        obtain ⟨g, rfl⟩ := hφ y
        exact ⟨QuotientGroup.mk g, rfl⟩
      let _instAct : MulAction (G ⧸ K) (G ⧸ M) :=
        { smul := fun q y ↦ Quotient.liftOn' q (fun g ↦ g • y) fun g₁ g₂ h12 ↦ by
            have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp h12
            rw [mem_fixingSubgroup_iff] at hmem
            have hfix : (g₁⁻¹ * g₂) • y = y := hmem y trivial
            calc g₁ • y = g₁ • ((g₁⁻¹ * g₂) • y) := by rw [hfix]
              _ = g₂ • y := by rw [← mul_smul, mul_inv_cancel_left]
          one_smul := fun y ↦ one_smul G y
          mul_smul := fun q₁ q₂ y ↦ Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ mul_smul g₁ g₂ y }
      have : FaithfulSMul (G ⧸ K) (G ⧸ M) := ⟨fun {q₁ q₂} h ↦
        Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h ↦ by
          rw [QuotientGroup.eq, mem_fixingSubgroup_iff]
          intro y _
          have hy : g₁ • y = g₂ • y := h y
          rw [mul_smul, ← hy, inv_smul_smul]) h⟩
      have hprimG : IsPreprimitive G (G ⧸ M) := isPreprimitive_quotient_of_isCoatom hM
      have : Nontrivial (G ⧸ M) := by
        have hex : ∃ g : G, g ∉ M := by
          by_contra hall; push Not at hall
          exact hM.1 (le_antisymm le_top fun g _ ↦ hall g)
        obtain ⟨g, hg⟩ := hex
        refine ⟨⟨QuotientGroup.mk g, QuotientGroup.mk 1, fun h ↦ hg ?_⟩⟩
        rw [QuotientGroup.eq] at h
        simpa using M.inv_mem h
      have : IsPreprimitive (G ⧸ K) (G ⧸ M) := by
        let y : G ⧸ M := QuotientGroup.mk 1
        rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer (G := G) y]
          at hprimG
        rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer (G := G ⧸ K) y]
        refine ⟨⟨fun a b ↦ by
          obtain ⟨g, rfl⟩ := hprimG.1.exists_smul_eq a b
          exact ⟨QuotientGroup.mk g, rfl⟩⟩, ?_⟩
        have hKstab : K ≤ stabilizer G y := fun g hg ↦ by
          rw [mem_fixingSubgroup_iff] at hg
          exact hg y trivial
        have hstab_eq : stabilizer (G ⧸ K) y = (stabilizer G y).map (QuotientGroup.mk' K) := by
          ext q
          refine Quotient.inductionOn' q fun g ↦ ?_
          simp only [mem_stabilizer_iff, Subgroup.mem_map, QuotientGroup.mk'_apply]
          constructor
          · intro hg; exact ⟨g, hg, rfl⟩
          · rintro ⟨g', hg', hqq⟩
            have hmem : g'⁻¹ * g ∈ K := QuotientGroup.eq.mp hqq
            rw [mem_fixingSubgroup_iff] at hmem
            have hfix : (g'⁻¹ * g) • y = y := hmem y trivial
            calc g • y = g' • ((g'⁻¹ * g) • y) := by rw [← mul_smul, mul_inv_cancel_left]
              _ = g' • y := by rw [hfix]
              _ = y := hg'
        rw [hstab_eq]
        have hco := hprimG.2
        refine ⟨fun htop ↦ hco.1 (le_antisymm le_top fun g _ ↦ ?_), fun L hL ↦ ?_⟩
        · obtain ⟨g', hg', hqq⟩ :
              QuotientGroup.mk g ∈ (stabilizer G y).map (QuotientGroup.mk' K) :=
            htop ▸ Subgroup.mem_top _
          have hmem : g'⁻¹ * g ∈ K := QuotientGroup.eq.mp hqq
          have : g = g' * (g'⁻¹ * g) := by group
          rw [this]
          exact (stabilizer G y).mul_mem hg' (hKstab hmem)
        · let L' := L.comap (QuotientGroup.mk' K)
          have hlt : stabilizer G y < L' := by
            refine lt_of_le_of_ne (fun g hg ↦ hL.le ⟨g, hg, rfl⟩) fun hEq ↦ hL.ne ?_
            ext q
            refine Quotient.inductionOn' q fun g ↦ ?_
            exact ⟨fun h ↦ hL.le h, fun hg ↦ ⟨g, hEq ▸ hg, rfl⟩⟩
          have htop' : L' = ⊤ := hco.2 L' hlt
          ext q
          refine Quotient.inductionOn' q fun g ↦ ?_
          have hgL : g ∈ L' := htop' ▸ Subgroup.mem_top g
          simp only [Subgroup.mem_top, iff_true]
          exact hgL
      have hGM_le : Nat.card (G ⧸ M) ≤ Nat.card Ω := by
        have hidx1 : M.index ≤ (stabilizer G x).index := by
          have hdvd : M.index ∣ (stabilizer G x).index := Subgroup.index_dvd_of_le hGxM
          have hpos : 0 < (stabilizer G x).index := Nat.card_pos
          exact Nat.le_of_dvd hpos hdvd
        have hcard1 : Nat.card (G ⧸ M) = M.index := rfl
        have hcard2 : (stabilizer G x).index = Nat.card Ω := by
          have e := MulAction.orbitEquivQuotientStabilizer G x
          have horb : orbit G x = Set.univ := by
            ext y; simp only [Set.mem_univ, iff_true]; exact exists_smul_eq G x y
          have e' : Ω ≃ G ⧸ stabilizer G x :=
            (Equiv.Set.univ Ω).symm.trans
              ((Equiv.subtypeEquivRight fun y ↦ by simp [horb]).trans e)
          exact (Nat.card_congr e').symm
        omega
      have hbij : Function.Bijective ψ :=
        lem_prim_topquotient hOS hSchreier hGL hk (lt_of_le_of_lt hGM_le hΩcard) ψ hψ
      have hker_eq : φ.ker = K := by
        refine le_antisymm (fun g hg ↦ ?_) hKle
        have h1 : ψ (QuotientGroup.mk g) = ψ 1 := by
          simp only [ψ, QuotientGroup.lift_mk, map_one]
          exact hg
        exact (QuotientGroup.eq_one_iff g).mp (hbij.1 h1)
      apply hM.1
      refine le_antisymm le_top fun g _ ↦ ?_
      obtain ⟨h, hh, hφh⟩ : φ g ∈ (stabilizer G x).map φ := hstab_top ▸ Subgroup.mem_top (φ g)
      have hmem : h⁻¹ * g ∈ φ.ker := by
        change φ (h⁻¹ * g) = 1
        rw [map_mul, map_inv, hφh, inv_mul_cancel]
      have hg_eq : g = h * (h⁻¹ * g) := by group
      rw [hg_eq]
      exact M.mul_mem (hGxM hh) (hKM (hker_eq ▸ hmem))
    · have hφK_surj : Function.Surjective (φ.comp K.subtype) := fun y ↦ by
        obtain ⟨g, hg, rfl⟩ : y ∈ K.map φ := hKtop ▸ Subgroup.mem_top y
        exact ⟨⟨g, hg⟩, rfl⟩
      let ι := MulAction.orbitRel.Quotient K Ω
      have : Finite ι := Quotient.finite _
      let orbOf : ι → Set Ω := fun q ↦ Quotient.liftOn' q (fun y ↦ orbit K y) fun y₁ y₂ h12 ↦
        MulAction.orbit_eq_iff.mpr h12
      let restKer : ι → Subgroup K := fun q ↦ fixingSubgroup K (orbOf q)
      have hrestNorm : ∀ q : ι, (restKer q).Normal := fun q ↦
        fixingSubgroup_normal_of_smul_invariant fun g y hy ↦ by
          refine Quotient.inductionOn' q (fun z hz ↦ ?_) hy
          obtain ⟨a, rfl⟩ := hz
          exact ⟨g * a, by dsimp; rw [mul_smul]⟩
      let ψq : ∀ q : ι, K →* K ⧸ restKer q := fun q ↦ QuotientGroup.mk' (restKer q)
      have hsub : ∀ g : K, (∀ q : ι, ψq q g = 1) → g = 1 := fun g hg ↦ by
        apply Subtype.ext
        exact eq_of_smul_eq_smul (α := Ω) fun y ↦ by
          have hmem : g ∈ restKer (Quotient.mk'' y) := (QuotientGroup.eq_one_iff g).mp (hg _)
          rw [mem_fixingSubgroup_iff] at hmem
          have hy := hmem y (mem_orbit_self y)
          change (g : G) • y = (1 : G) • y
          rw [one_smul]
          exact hy
      obtain ⟨q₀, hq₀le, _⟩ := lem_topfactor ψq (fun q ↦ QuotientGroup.mk'_surjective (restKer q))
        hsub (φ.comp K.subtype) hφK_surj hnonab
      have hKx_ker : fixingSubgroup K (orbit K x) ≤ (φ.comp K.subtype).ker := by
        refine Quotient.inductionOn' q₀ (fun y hy ↦ ?_) hq₀le
        obtain ⟨g, rfl⟩ := exists_smul_eq G y x
        intro a ha
        have hgmem : g⁻¹ * a.1 * g ∈ K := by
          simpa using hKnorm.conj_mem a.1 a.2 g⁻¹
        have hfix : (⟨g⁻¹ * a.1 * g, hgmem⟩ : K) ∈ restKer (Quotient.mk'' y) := by
          rw [mem_fixingSubgroup_iff]
          intro z hz
          obtain ⟨b, rfl⟩ := hz
          have hgb : g * b.1 * g⁻¹ ∈ K := hKnorm.conj_mem b.1 b.2 g
          have hgz : g • (b • y) ∈ orbit K (g • y) :=
            ⟨⟨g * b.1 * g⁻¹, hgb⟩, by
              change (g * b.1 * g⁻¹) • (g • y) = g • (b.1 • y)
              simp [mul_smul]⟩
          rw [mem_fixingSubgroup_iff] at ha
          have ha_fix : a.1 • (g • (b • y)) = g • (b • y) := ha (g • (b • y)) hgz
          change (g⁻¹ * a.1 * g) • (b • y) = b • y
          calc (g⁻¹ * a.1 * g) • (b • y) = g⁻¹ • (a.1 • (g • (b • y))) := by simp [mul_smul]
            _ = g⁻¹ • (g • (b • y)) := by rw [ha_fix]
            _ = b • y := inv_smul_smul g (b • y)
        have hker_conj : (φ.comp K.subtype) ⟨g⁻¹ * a.1 * g, hgmem⟩ = 1 :=
          hy ((QuotientGroup.eq_one_iff _).mpr hfix)
        change φ (g⁻¹ * a.1 * g) = 1 at hker_conj
        rw [map_mul, map_mul, map_inv] at hker_conj
        change φ a.1 = 1
        have := congrArg (fun z ↦ φ g * z * (φ g)⁻¹) hker_conj
        simpa [mul_assoc] using this
      let N_x : Subgroup K := fixingSubgroup K (orbit K x)
      have : N_x.Normal := fixingSubgroup_normal_of_smul_invariant fun g z hz ↦ by
        obtain ⟨b, rfl⟩ := hz
        exact ⟨g * b, by dsimp; rw [mul_smul]⟩
      let _instActK : MulAction (K ⧸ N_x) (orbit K x) :=
        { smul := fun q z ↦ Quotient.liftOn' q (fun a ↦ ⟨a • z.1, by
            obtain ⟨b, hb⟩ := z.2
            dsimp at hb
            exact ⟨a * b, by dsimp; rw [mul_smul, hb]⟩⟩) fun a₁ a₂ h12 ↦ by
            apply Subtype.ext
            have hmem : a₁⁻¹ * a₂ ∈ N_x := QuotientGroup.leftRel_apply.mp h12
            rw [mem_fixingSubgroup_iff] at hmem
            have hfix : (a₁⁻¹ * a₂) • z.1 = z.1 := hmem z.1 z.2
            calc a₁ • z.1 = a₁ • ((a₁⁻¹ * a₂) • z.1) := by rw [hfix]
              _ = a₂ • z.1 := by rw [← mul_smul, mul_inv_cancel_left]
          one_smul := fun z ↦ Subtype.ext (one_smul K z.1)
          mul_smul := fun q₁ q₂ z ↦ Quotient.inductionOn₂' q₁ q₂ fun a₁ a₂ ↦
            Subtype.ext (mul_smul a₁ a₂ z.1) }
      have : FaithfulSMul (K ⧸ N_x) (orbit K x) := ⟨fun {q₁ q₂} h ↦
        Quotient.inductionOn₂' q₁ q₂ (fun a₁ a₂ h ↦ by
          rw [QuotientGroup.eq, mem_fixingSubgroup_iff]
          intro z hz
          have hz' : a₁ • z = a₂ • z := congrArg Subtype.val (h ⟨z, hz⟩)
          rw [mul_smul, ← hz', inv_smul_smul]) h⟩
      have : IsPretransitive (K ⧸ N_x) (orbit K x) := ⟨fun z₁ z₂ ↦ by
        obtain ⟨a₁, ha₁⟩ := z₁.2
        obtain ⟨a₂, ha₂⟩ := z₂.2
        refine ⟨QuotientGroup.mk (a₂ * a₁⁻¹), Subtype.ext ?_⟩
        change (a₂ * a₁⁻¹) • z₁.1 = z₂.1
        rw [← ha₁, ← ha₂, mul_smul, inv_smul_smul]⟩
      let ψ_x : K ⧸ N_x →* alternatingGroup (Fin k) :=
        QuotientGroup.lift N_x (φ.comp K.subtype) hKx_ker
      have hψx_surj : Function.Surjective ψ_x := fun y ↦ by
        obtain ⟨a, rfl⟩ := hφK_surj y
        exact ⟨QuotientGroup.mk a, rfl⟩
      have hKlt : Nat.card (K ⧸ N_x) < m := by
        have h1 : Nat.card (K ⧸ N_x) ≤ Nat.card K :=
          Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N_x)
        have hKltG : Nat.card K < Nat.card G := by
          have hle : Nat.card K ≤ Nat.card G :=
            Nat.card_le_card_of_injective K.subtype Subtype.val_injective
          refine lt_of_le_of_ne hle fun heq ↦ hM.1 (le_antisymm le_top fun g _ ↦ hKM ?_)
          have : Fintype K := Fintype.ofFinite K
          have : Fintype G := Fintype.ofFinite G
          have hbij : Function.Bijective K.subtype :=
            (Fintype.bijective_iff_injective_and_card _).mpr
              ⟨Subtype.val_injective, by simpa [Nat.card_eq_fintype_card] using heq⟩
          obtain ⟨a, ha⟩ := hbij.2 g
          exact ha ▸ a.2
        omega
      have horb_le : Nat.card (orbit K x) ≤ Nat.card Ω :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hIH := ih (Nat.card (K ⧸ N_x)) hKlt rfl hk (lt_of_le_of_lt horb_le hΩcard)
        ψ_x hψx_surj ⟨x, mem_orbit_self x⟩
      have hKx_map_eq : (stabilizer K x).map (φ.comp K.subtype) =
          (stabilizer (K ⧸ N_x) (⟨x, mem_orbit_self x⟩ : orbit K x)).map ψ_x := by
        ext y
        simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.coe_subtype]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨QuotientGroup.mk a, Subtype.ext ha, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨a, congrArg Subtype.val hq, rfl⟩
      have hKx_norm : ((stabilizer K x).map (φ.comp K.subtype)).Normal := by
        constructor
        intro y hy z
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨g, hg, rfl⟩ : z ∈ (stabilizer G x).map φ := hstab_top ▸ Subgroup.mem_top z
        refine ⟨⟨g * a.1 * g⁻¹, hKnorm.conj_mem a.1 a.2 g⟩, ?_, by simp [map_mul, map_inv]⟩
        change (g * a.1 * g⁻¹) • x = x
        have hgx : g • x = x := hg
        have hgix : g⁻¹ • x = x := by
          have := congrArg (g⁻¹ • ·) hgx
          simpa [inv_smul_smul] using this.symm
        have hax : a.1 • x = x := ha
        rw [mul_smul, mul_smul, hgix, hax, hgx]
      have hKx_bot : (stabilizer K x).map (φ.comp K.subtype) = ⊥ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right (hKx_map_eq ▸ hIH)
      have hKx_le : stabilizer K x ≤ (φ.comp K.subtype).ker := fun a ha ↦
        Subgroup.mem_bot.mp (hKx_bot ▸ ⟨a, ha, rfl⟩)
      have hidx_le : Nat.card (alternatingGroup (Fin k)) ≤ (stabilizer K x).index := by
        have hidx1 : (φ.comp K.subtype).ker.index ≤ (stabilizer K x).index := by
          have hdvd := Subgroup.index_dvd_of_le hKx_le
          have hpos : 0 < (stabilizer K x).index := Nat.card_pos
          exact Nat.le_of_dvd hpos hdvd
        have hidx2 : (φ.comp K.subtype).ker.index = Nat.card (alternatingGroup (Fin k)) :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hφK_surj).toEquiv
        omega
      have horb_eq : (stabilizer K x).index = Nat.card (orbit K x) :=
        (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K x)).symm
      have hcard_alt : Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 :=
        natCard_alternatingGroup' (by omega)
      have hlt := two_pow_sub_two_lt_half_factorial' hk
      omega

/-- **Lemma `lem:proper`.** Let `G` be a finite group acting faithfully and transitively on a
finite set `Ω`, and let `φ : G →* Alt(k)` be a surjective homomorphism with `9 ≤ k` and
`Nat.card Ω < 2 ^ (k - 2)`. Then `φ(G_x) ≠ ⊤` for every `x ∈ Ω`. -/
theorem lem_proper {G : Type u} {Ω : Type v} [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω]
    [Finite Ω] [IsPretransitive G Ω]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    {k : ℕ} (hk : 9 ≤ k)
    (hcard : Nat.card Ω < 2 ^ (k - 2)) (φ : G →* alternatingGroup (Fin k))
    (hφ : Function.Surjective φ) (x : Ω) :
    (stabilizer G x).map φ ≠ ⊤ :=
  lem_proper_aux hOS hSchreier hGL (Nat.card G) rfl hk hcard φ hφ x

/-- **Lemma `lem:proper1`.** Let `G` be a finite group acting faithfully on a finite set `Ω` (not
necessarily transitively), and let `φ : G →* Alt(k)` be a surjective homomorphism with `9 ≤ k`
and every `G`-orbit of size `< 2 ^ (k - 2)`. Then there exists `x ∈ Ω` with `φ(G_x) ≠ ⊤`. -/
theorem lem_proper1 {G : Type u} {Ω : Type v} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Finite Ω]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    {k : ℕ} (hk : 9 ≤ k)
    (horb : ∀ x : Ω, Nat.card (orbit G x) < 2 ^ (k - 2))
    (φ : G →* alternatingGroup (Fin k)) (hφ : Function.Surjective φ) :
    ∃ x : Ω, (stabilizer G x).map φ ≠ ⊤ := by
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  have hnonab := alternating_nonabelian (k := k) (by omega)
  let ι := MulAction.orbitRel.Quotient G Ω
  have : Finite ι := Quotient.finite _
  let orbOf : ι → Set Ω := fun q ↦ Quotient.liftOn' q (fun y ↦ orbit G y) fun y₁ y₂ h12 ↦
    MulAction.orbit_eq_iff.mpr h12
  let restKer : ι → Subgroup G := fun q ↦ fixingSubgroup G (orbOf q)
  have hrestNorm : ∀ q : ι, (restKer q).Normal := fun q ↦
    fixingSubgroup_normal_of_smul_invariant fun g y hy ↦ by
      refine Quotient.inductionOn' q (fun z hz ↦ ?_) hy
      obtain ⟨a, rfl⟩ := hz
      exact ⟨g * a, by dsimp; rw [mul_smul]⟩
  let ψq : ∀ q : ι, G →* G ⧸ restKer q := fun q ↦ QuotientGroup.mk' (restKer q)
  have hsub : ∀ g : G, (∀ q : ι, ψq q g = 1) → g = 1 := fun g hg ↦
    eq_of_smul_eq_smul (α := Ω) fun y ↦ by
      have hmem : g ∈ restKer (Quotient.mk'' y) := (QuotientGroup.eq_one_iff g).mp (hg _)
      rw [mem_fixingSubgroup_iff] at hmem
      simpa using hmem y (mem_orbit_self y)
  obtain ⟨q₀, hq₀le, _⟩ := lem_topfactor ψq (fun q ↦ QuotientGroup.mk'_surjective (restKer q))
    hsub φ hφ hnonab
  refine Quotient.inductionOn' q₀ (fun x hx ↦ ?_) hq₀le
  let N_x : Subgroup G := fixingSubgroup G (orbit G x)
  have : N_x.Normal := fixingSubgroup_normal_of_smul_invariant fun g z hz ↦ by
    obtain ⟨b, rfl⟩ := hz
    exact ⟨g * b, by dsimp; rw [mul_smul]⟩
  have hNx_le : N_x ≤ φ.ker := fun g hg ↦ hx ((QuotientGroup.eq_one_iff g).mpr hg)
  let _instAct : MulAction (G ⧸ N_x) (orbit G x) :=
    { smul := fun q z ↦ Quotient.liftOn' q (fun a ↦ ⟨a • z.1, by
        obtain ⟨b, hb⟩ := z.2
        dsimp at hb
        exact ⟨a * b, by dsimp; rw [mul_smul, hb]⟩⟩) fun a₁ a₂ h12 ↦ by
        apply Subtype.ext
        have hmem : a₁⁻¹ * a₂ ∈ N_x := QuotientGroup.leftRel_apply.mp h12
        rw [mem_fixingSubgroup_iff] at hmem
        have hfix : (a₁⁻¹ * a₂) • z.1 = z.1 := hmem z.1 z.2
        calc a₁ • z.1 = a₁ • ((a₁⁻¹ * a₂) • z.1) := by rw [hfix]
          _ = a₂ • z.1 := by rw [← mul_smul, mul_inv_cancel_left]
      one_smul := fun z ↦ Subtype.ext (one_smul G z.1)
      mul_smul := fun q₁ q₂ z ↦ Quotient.inductionOn₂' q₁ q₂ fun a₁ a₂ ↦
        Subtype.ext (mul_smul a₁ a₂ z.1) }
  have : FaithfulSMul (G ⧸ N_x) (orbit G x) := ⟨fun {q₁ q₂} h ↦
    Quotient.inductionOn₂' q₁ q₂ (fun a₁ a₂ h ↦ by
      rw [QuotientGroup.eq, mem_fixingSubgroup_iff]
      intro z hz
      have hz' : a₁ • z = a₂ • z := congrArg Subtype.val (h ⟨z, hz⟩)
      rw [mul_smul, ← hz', inv_smul_smul]) h⟩
  have : IsPretransitive (G ⧸ N_x) (orbit G x) := ⟨fun z₁ z₂ ↦ by
    obtain ⟨a₁, ha₁⟩ := z₁.2
    obtain ⟨a₂, ha₂⟩ := z₂.2
    refine ⟨QuotientGroup.mk (a₂ * a₁⁻¹), Subtype.ext ?_⟩
    change (a₂ * a₁⁻¹) • z₁.1 = z₂.1
    rw [← ha₁, ← ha₂, mul_smul, inv_smul_smul]⟩
  let ψ_x : G ⧸ N_x →* alternatingGroup (Fin k) := QuotientGroup.lift N_x φ hNx_le
  have hψx_surj : Function.Surjective ψ_x := fun y ↦ by
    obtain ⟨g, rfl⟩ := hφ y
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hne := lem_proper hOS hSchreier hGL hk (horb x) ψ_x hψx_surj ⟨x, mem_orbit_self x⟩
  refine ⟨x, fun htop ↦ hne ?_⟩
  refine le_antisymm le_top fun y _ ↦ ?_
  obtain ⟨g, hg, rfl⟩ : y ∈ (stabilizer G x).map φ := htop ▸ Subgroup.mem_top y
  exact ⟨QuotientGroup.mk g, Subtype.ext hg, rfl⟩

/-- **Theorem `thm:unaffected` (Unaffected Stabilizer Theorem).** Let `G` be a finite group acting
faithfully on a finite set `Ω`, and let `φ : G →* Sym(k)` be a giant representation
(`IsGiantRep φ`) with `9 ≤ k` and every `G`-orbit of size `< 2 ^ (k - 2)`. Let
`D = {x : Ω | ¬ IsAffected φ x}` be the set of unaffected elements. Then the pointwise stabilizer
`G_(D)` still maps onto `Alt(k)`: `alternatingGroup (Fin k) ≤ (fixingSubgroup G D).map φ`. -/
theorem thm_unaffected {G : Type u} {Ω : Type v} [Group G] [Finite G] [MulAction G Ω]
    [Finite Ω]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    {k : ℕ} (hk : 9 ≤ k)
    (horb : ∀ x : Ω, Nat.card (orbit G x) < 2 ^ (k - 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) :
    alternatingGroup (Fin k) ≤ (fixingSubgroup G {x : Ω | ¬ IsAffected φ x}).map φ := by
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  let G₁ : Subgroup G := (alternatingGroup (Fin k)).comap φ
  let φ₁ : G₁ →* alternatingGroup (Fin k) :=
    { toFun := fun g ↦ ⟨φ g.1, g.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul φ a.1 b.1) }
  have hφ₁_surj : Function.Surjective φ₁ := fun y ↦ by
    obtain ⟨g, hg⟩ : (y : Perm (Fin k)) ∈ φ.range := (isGiantRep_iff.mp hgiant) y.2
    have hg1 : g ∈ G₁ := by
      change φ g ∈ alternatingGroup (Fin k)
      rw [hg]
      exact y.2
    exact ⟨⟨g, hg1⟩, Subtype.ext hg⟩
  let D : Set Ω := {x : Ω | ¬ IsAffected φ x}
  have hD_inv : ∀ (g : G₁) (x : Ω), x ∈ D → g • x ∈ D := by
    intro g x hx haff
    apply hx
    rw [isAffected_iff] at haff ⊢
    intro hle
    apply haff
    intro σ hσ
    have hconj : (φ g.1)⁻¹ * σ * φ g.1 ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, mem_alternatingGroup.mp hσ]
      simp
    obtain ⟨h, hh, hφh⟩ := hle hconj
    refine ⟨g.1 * h * g.1⁻¹, ?_, ?_⟩
    · change (g.1 * h * g.1⁻¹) • (g.1 • x) = g.1 • x
      have hh' : h • x = x := hh
      calc (g.1 * h * g.1⁻¹) • (g.1 • x) = g.1 • (h • (g.1⁻¹ • (g.1 • x))) := by simp [mul_smul]
        _ = g.1 • (h • x) := by rw [inv_smul_smul]
        _ = g.1 • x := by rw [hh']
    · rw [map_mul, map_mul, map_inv, hφh]
      group
  let F : Subgroup G₁ := fixingSubgroup G₁ D
  have hFnorm : F.Normal := fixingSubgroup_normal_of_smul_invariant hD_inv
  have hFmap_norm : (F.map φ₁).Normal := hFnorm.map φ₁ hφ₁_surj
  have hFtop : F.map φ₁ = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (F.map φ₁) with hbot | htop
    · exfalso
      have hFle : F ≤ φ₁.ker := fun g hg ↦ Subgroup.mem_bot.mp (hbot ▸ ⟨g, hg, rfl⟩)
      let _instAct : MulAction (G₁ ⧸ F) D :=
        { smul := fun q x ↦ Quotient.liftOn' q (fun g ↦ ⟨g • x.1, hD_inv g x.1 x.2⟩)
            fun g₁ g₂ h12 ↦ by
              apply Subtype.ext
              have hmem : g₁⁻¹ * g₂ ∈ F := QuotientGroup.leftRel_apply.mp h12
              rw [mem_fixingSubgroup_iff] at hmem
              have hfix : (g₁⁻¹ * g₂) • x.1 = x.1 := hmem x.1 x.2
              calc g₁ • x.1 = g₁ • ((g₁⁻¹ * g₂) • x.1) := by rw [hfix]
                _ = g₂ • x.1 := by rw [← mul_smul, mul_inv_cancel_left]
          one_smul := fun x ↦ Subtype.ext (one_smul G₁ x.1)
          mul_smul := fun q₁ q₂ x ↦ Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦
            Subtype.ext (mul_smul g₁ g₂ x.1) }
      have : FaithfulSMul (G₁ ⧸ F) D := ⟨fun {q₁ q₂} h ↦
        Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h ↦ by
          rw [QuotientGroup.eq, mem_fixingSubgroup_iff]
          intro x hx
          have hx' : g₁ • x = g₂ • x := congrArg Subtype.val (h ⟨x, hx⟩)
          rw [mul_smul, ← hx', inv_smul_smul]) h⟩
      have horbD : ∀ x : D, Nat.card (orbit (G₁ ⧸ F) x) < 2 ^ (k - 2) := by
        intro x
        let f : orbit (G₁ ⧸ F) x → orbit G x.1 := fun y ↦ ⟨y.1.1, by
          obtain ⟨q, hq⟩ := y.2
          refine Quotient.inductionOn' q (fun g hg ↦ ⟨g.1, congrArg Subtype.val hg⟩) hq⟩
        have hfinj : Function.Injective f := fun y₁ y₂ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : orbit G x.1 ↦ z.1) h))
        exact lt_of_le_of_lt (Nat.card_le_card_of_injective f hfinj) (horb x.1)
      let ψ : G₁ ⧸ F →* alternatingGroup (Fin k) := QuotientGroup.lift F φ₁ hFle
      have hψ_surj : Function.Surjective ψ := fun y ↦ by
        obtain ⟨g, rfl⟩ := hφ₁_surj y
        exact ⟨QuotientGroup.mk g, rfl⟩
      obtain ⟨x, hxne⟩ := lem_proper1 hOS hSchreier hGL hk horbD ψ hψ_surj
      apply hxne
      refine le_antisymm le_top fun σ _ ↦ ?_
      have hnotaff : alternatingGroup (Fin k) ≤ (stabilizer G x.1).map φ := by
        have hxD : ¬ IsAffected φ x.1 := x.2
        rw [isAffected_iff] at hxD
        exact not_not.mp hxD
      obtain ⟨g, hg, hφg⟩ := hnotaff σ.2
      have hg1 : g ∈ G₁ := by
        change φ g ∈ alternatingGroup (Fin k)
        rw [hφg]
        exact σ.2
      refine ⟨QuotientGroup.mk ⟨g, hg1⟩, Subtype.ext hg, Subtype.ext hφg⟩
    · exact htop
  intro σ hσ
  obtain ⟨g, hg, hφg⟩ : (⟨σ, hσ⟩ : alternatingGroup (Fin k)) ∈ F.map φ₁ :=
    hFtop ▸ Subgroup.mem_top _
  refine ⟨g.1, ?_, congrArg Subtype.val hφg⟩
  have hg' : g ∈ fixingSubgroup G₁ D := hg
  rw [mem_fixingSubgroup_iff] at hg'
  exact (mem_fixingSubgroup_iff G).mpr hg'

end Papers.arxiv_1512_03547
