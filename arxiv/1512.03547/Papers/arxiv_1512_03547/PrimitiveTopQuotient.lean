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
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
import Papers.arxiv_1512_03547.Quotients
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Linarith

/-!
# Section 8.2: Primitive Groups with Large Alternating Quotients

Section 8.2 (`main.tex:4789–4857`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `cor_onan`: Corollary `cor:onan` (O'Nan–Scott–Aschbacher) — if `G` acts faithfully and
  primitively on a finite nontrivial `Ω` with nonabelian socle `Soc(G) ≃* (Fin s → T)` (`T`
  nonabelian simple), then `5 ^ s ≤ Nat.card Ω`.
- `lem_prim_topquotient`: Lemma `lem:prim-topquotient` — if `G` acts faithfully and primitively on
  finite `Ω` and `φ : G →* Alt(k)` is surjective with `9 ≤ k` and `Nat.card Ω < 2 ^ (k - 2)`,
  then `φ` is bijective (`G ≃* Alt(k)`).
-/

public section

open Equiv Equiv.Perm MulAction

namespace Papers.arxiv_1512_03547

universe u v

/-! ### Helper arithmetic and finite-group lemmas -/

private lemma two_mul_natCard_alternatingGroup {k : ℕ} (hk : 2 ≤ k) :
    2 * Nat.card (alternatingGroup (Fin k)) = k.factorial := by
  have h1 := Subgroup.card_mul_index (alternatingGroup (Fin k))
  have hidx : (alternatingGroup (Fin k)).index = 2 := by
    have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    exact alternatingGroup.index_eq_two
  rw [hidx, Nat.card_eq_fintype_card (α := Perm (Fin k)), Fintype.card_perm, Fintype.card_fin] at h1
  linarith

private lemma natCard_alternatingGroup {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 := by
  have h := two_mul_natCard_alternatingGroup hk
  omega

private lemma two_pow_sub_two_lt_half_factorial {k : ℕ} (hk : 9 ≤ k) :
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

private lemma factorial_lt_half_factorial_of_lt {s k : ℕ} (hk : 3 ≤ k) (hsk : s < k) :
    s.factorial < k.factorial / 2 := by
  have hsle : s ≤ k - 1 := Nat.le_sub_one_of_lt hsk
  have h1 : s.factorial ≤ (k - 1).factorial := Nat.factorial_le hsle
  have h2 : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hpos : 0 < (k - 1).factorial := Nat.factorial_pos _
  have heven : 2 ∣ k.factorial := Nat.dvd_factorial (by decide) (by omega)
  obtain ⟨q, hq⟩ := heven
  have hdiv : (2 * q) / 2 = q := Nat.mul_div_right q (by decide)
  rw [hq, hdiv]
  nlinarith

private lemma sixty_pow_sub_one_ge_five_pow {m : ℕ} (hm : 2 ≤ m) :
    5 ^ m ≤ 60 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have h5 : 5 ≤ 60 := by decide
    exact Nat.mul_le_mul ih h5

private lemma not_isSolvable_alternatingGroup {k : ℕ} (hk : 5 ≤ k) :
    ¬ Group.IsSolvable (alternatingGroup (Fin k)) := by
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  have hnonab : ∃ a b : alternatingGroup (Fin k), a * b ≠ b * a := by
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
  intro hsolv
  have hcomm := commutator_top_eq_top_of_isSimpleGroup hnonab
  have hder : ∀ n, Subgroup.derivedSeries (alternatingGroup (Fin k)) n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ, ih, hcomm]
  obtain ⟨n, hn⟩ := hsolv
  rw [hder n] at hn
  obtain ⟨a, b, hab⟩ := hnonab
  have ha : a = 1 := Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top a)
  have hb : b = 1 := Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top b)
  exact hab (by simp [ha, hb])

private lemma five_le_natCard_of_faithful_isNonabelianSimple {T Ω : Type*}
    [Group T] [Finite T] [Group.IsNonabelianSimple T] [Finite Ω]
    [MulAction T Ω] [FaithfulSMul T Ω] : 5 ≤ Nat.card Ω := by
  by_contra hlt
  push Not at hlt
  have h60 : 60 ≤ Nat.card T := TauCeti.sixty_le_natCard_of_isNonabelianSimple T
  have hinj : Function.Injective (MulAction.toPermHom T Ω) := fun a b h ↦
    eq_of_smul_eq_smul fun ω ↦ by
      have := Equiv.congr_fun h ω
      simpa using this
  have hle : Nat.card T ≤ Nat.card (Perm Ω) := Nat.card_le_card_of_injective _ hinj
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  rw [Nat.card_eq_fintype_card (α := Ω)] at hlt
  rw [Nat.card_eq_fintype_card (α := Perm Ω), Fintype.card_perm] at hle
  have hfac : (Fintype.card Ω).factorial ≤ 24 := by
    have h4 : Fintype.card Ω ≤ 4 := by omega
    calc (Fintype.card Ω).factorial ≤ Nat.factorial 4 := Nat.factorial_le h4
      _ = 24 := by decide
  omega

/-! ### Minimal normal subgroups and automorphism permutation action on `Fin s → T` -/

/-- The `i`-th coordinate subgroup of `Fin s → T`. -/
private def coordSubgroup {s : ℕ} {T : Type*} [Group T] (i : Fin s) :
    Subgroup (Fin s → T) where
  carrier := {f | ∀ j ≠ i, f j = 1}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb j hj := by simp [ha j hj, hb j hj]
  inv_mem' {a} ha j hj := by simp [ha j hj]

private instance coordSubgroup_normal {s : ℕ} {T : Type*} [Group T] (i : Fin s) :
    (coordSubgroup (T := T) i).Normal where
  conj_mem a ha g j hj := by
    simp only [coordSubgroup, Subgroup.mem_mk] at ha ⊢
    simp [ha j hj]

private def coordMulEquiv {s : ℕ} {T : Type*} [Group T] (i : Fin s) :
    T ≃* coordSubgroup (T := T) i where
  toFun t := ⟨Function.update (1 : Fin s → T) i t, fun j hj ↦ by
    simpa using Function.update_of_ne hj t (1 : Fin s → T)⟩
  invFun f := f.1 i
  left_inv t := by simp
  right_inv f := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, f.2 j hji]
  map_mul' a b := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]

private lemma coordSubgroup_ne_bot {s : ℕ} {T : Type*} [Group T] [Nontrivial T] (i : Fin s) :
    coordSubgroup (T := T) i ≠ ⊥ := by
  intro h
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have hmem : (coordMulEquiv i t : Fin s → T) ∈ (⊥ : Subgroup (Fin s → T)) :=
    h ▸ (coordMulEquiv i t).2
  have h1 : (coordMulEquiv i t : Fin s → T) i = 1 := by
    rw [Subgroup.mem_bot.mp hmem]; rfl
  exact ht (by simpa [coordMulEquiv] using h1)

private lemma coordSubgroup_le_of_normal_of_apply_ne_one {s : ℕ} {T : Type*}
    [Group T] [Group.IsNonabelianSimple T]
    {M : Subgroup (Fin s → T)} (hMnorm : M.Normal) {x : Fin s → T} (hx : x ∈ M) {i : Fin s}
    (hxi : x i ≠ 1) : coordSubgroup (T := T) i ≤ M := by
  have hnotz : x i ∉ Subgroup.center T := by
    intro hz
    have hcenter : Subgroup.center T = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h | h
      · exact h
      · exfalso
        have hcomm : ∀ a b : T, a * b = b * a := fun a b ↦
          Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a
        exact Group.IsNonabelianSimple.not_isMulCommutative ⟨⟨hcomm⟩⟩
    exact hxi (Subgroup.mem_bot.mp (hcenter ▸ hz))
  rw [Subgroup.mem_center_iff] at hnotz
  push Not at hnotz
  obtain ⟨t, ht⟩ := hnotz
  let y : Fin s → T := (coordMulEquiv i t).1
  let c : Fin s → T := x * y * x⁻¹ * y⁻¹
  have hcM : c ∈ M := by
    have h1 : y * x⁻¹ * y⁻¹ ∈ M := hMnorm.conj_mem x⁻¹ (M.inv_mem hx) y
    have heq : c = x * (y * x⁻¹ * y⁻¹) := by simp [c, mul_assoc]
    rw [heq]
    exact M.mul_mem hx h1
  have hccoord : c ∈ coordSubgroup (T := T) i := by
    have h1 : x * y * x⁻¹ ∈ coordSubgroup (T := T) i :=
      (coordSubgroup_normal i).conj_mem y (coordMulEquiv i t).2 x
    exact (coordSubgroup i).mul_mem h1 ((coordSubgroup i).inv_mem (coordMulEquiv i t).2)
  have hcne : c ≠ 1 := by
    intro hc1
    have hci : c i = 1 := by rw [hc1]; rfl
    simp only [c, y, coordMulEquiv, Pi.mul_apply, Pi.inv_apply, MulEquiv.coe_mk] at hci
    have heq : x i * t = t * x i := by
      have := congrArg (· * (t * x i)) hci
      simpa [mul_assoc] using this
    exact ht heq.symm
  let K : Subgroup T := (M ⊓ coordSubgroup i).comap
    ((coordSubgroup (T := T) i).subtype.comp (coordMulEquiv i).toMonoidHom)
  have hKnorm : K.Normal := by
    constructor
    intro a ha g
    simp only [K, Subgroup.mem_comap, Subgroup.mem_inf, MonoidHom.comp_apply,
      Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom] at ha ⊢
    refine ⟨?_, ?_⟩
    · have hconj := hMnorm.conj_mem _ ha.1 ((coordMulEquiv i) g).1
      simpa [map_mul, map_inv] using hconj
    · exact ((coordMulEquiv i) (g * a * g⁻¹)).2
  have hKne : K ≠ ⊥ := by
    intro hKbot
    apply hcne
    have hmemK : (coordMulEquiv i).symm ⟨c, hccoord⟩ ∈ K := by
      simp [K, hcM, hccoord]
    have h1 : (coordMulEquiv i).symm ⟨c, hccoord⟩ = 1 :=
      Subgroup.mem_bot.mp (hKbot ▸ hmemK)
    have h2 : (⟨c, hccoord⟩ : coordSubgroup (T := T) i) = 1 := by
      rw [← (coordMulEquiv i).apply_symm_apply ⟨c, hccoord⟩, h1, map_one]
    exact congrArg Subtype.val h2
  have hKtop : K = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left hKne
  intro z hz
  have hmemK : (coordMulEquiv i).symm ⟨z, hz⟩ ∈ K := hKtop ▸ Subgroup.mem_top _
  simp only [K, Subgroup.mem_comap, Subgroup.mem_inf, MonoidHom.comp_apply,
    Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hmemK
  exact hmemK.1

private lemma eq_coordSubgroup_of_isMinimalNormal {s : ℕ} {T : Type*}
    [Group T] [Group.IsNonabelianSimple T]
    {M : Subgroup (Fin s → T)} (hM : PaperLib.Subgroup.IsMinimalNormal M) :
    ∃ i : Fin s, M = coordSubgroup (T := T) i := by
  have hne : M ≠ ⊥ := hM.2.1
  obtain ⟨x, hxM, hx1⟩ : ∃ x ∈ M, x ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm (fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx)) bot_le)
  have hex : ∃ i : Fin s, x i ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hx1 (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hle : coordSubgroup (T := T) i ≤ M :=
    coordSubgroup_le_of_normal_of_apply_ne_one hM.1 hxM hi
  refine ⟨i, ((hM.2.2 (coordSubgroup i) (coordSubgroup_normal i) hle).resolve_left
    (coordSubgroup_ne_bot i)).symm⟩

private lemma coordSubgroup_injective {s : ℕ} {T : Type*} [Group T] [Nontrivial T] :
    Function.Injective (coordSubgroup (s := s) (T := T)) := by
  intro i j hij
  by_contra hne
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have hmem : (coordMulEquiv i t : Fin s → T) ∈ coordSubgroup (T := T) j :=
    hij ▸ (coordMulEquiv i t).2
  have h1 := hmem i hne
  exact ht (by simpa [coordMulEquiv] using h1)

private lemma coordSubgroup_isMinimalNormal {s : ℕ} {T : Type*}
    [Group T] [Group.IsNonabelianSimple T] (i : Fin s) :
    PaperLib.Subgroup.IsMinimalNormal (coordSubgroup (T := T) i) := by
  refine ⟨coordSubgroup_normal i, coordSubgroup_ne_bot i, fun K hK hKle ↦ ?_⟩
  by_cases hKbot : K = ⊥
  · exact Or.inl hKbot
  · refine Or.inr ?_
    obtain ⟨x, hxK, hx1⟩ : ∃ x ∈ K, x ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hKbot (le_antisymm (fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx)) bot_le)
    have hxi : x i ≠ 1 := by
      intro h0
      apply hx1
      ext j
      by_cases hji : j = i
      · exact hji ▸ h0
      · exact hKle hxK j hji
    exact le_antisymm hKle (coordSubgroup_le_of_normal_of_apply_ne_one hK hxK hxi)

private lemma map_coordSubgroup_exists {s₁ s₂ : ℕ} {T₁ T₂ : Type*}
    [Group T₁] [Group.IsNonabelianSimple T₁] [Group T₂] [Group.IsNonabelianSimple T₂]
    (e : (Fin s₁ → T₁) ≃* (Fin s₂ → T₂)) (i : Fin s₁) :
    ∃ j : Fin s₂, (coordSubgroup (T := T₁) i).map e.toMonoidHom = coordSubgroup (T := T₂) j := by
  have hnorm : ((coordSubgroup (T := T₁) i).map e.toMonoidHom).Normal :=
    (coordSubgroup_normal i).map e.toMonoidHom e.surjective
  have hmin : PaperLib.Subgroup.IsMinimalNormal
      ((coordSubgroup (T := T₁) i).map e.toMonoidHom) := by
    refine ⟨hnorm, ?_, fun K hK hKle ↦ ?_⟩
    · intro hbot
      apply coordSubgroup_ne_bot (T := T₁) i
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        have hmem : e x ∈ (⊥ : Subgroup (Fin s₂ → T₂)) := hbot ▸ ⟨x, hx, rfl⟩
        exact e.injective (by simpa using Subgroup.mem_bot.mp hmem)
      · rintro rfl; exact one_mem _
    · by_cases hKbot : K = ⊥
      · exact Or.inl hKbot
      · refine Or.inr ?_
        let K' := K.comap e.toMonoidHom
        have hK'norm : K'.Normal := Subgroup.Normal.comap hK e.toMonoidHom
        have hK'ne : K' ≠ ⊥ := by
          intro hbot
          apply hKbot
          ext y
          simp only [Subgroup.mem_bot]
          constructor
          · intro hy
            have : e.symm y ∈ K' := by simpa [K'] using hy
            have h1 := Subgroup.mem_bot.mp (hbot ▸ this)
            simpa using congrArg e h1
          · rintro rfl; exact one_mem _
        have hK'le : K' ≤ coordSubgroup (T := T₁) i := by
          intro x hx
          obtain ⟨z, hz, hzx⟩ := hKle hx
          exact (e.injective hzx) ▸ hz
        have hEq := ((coordSubgroup_isMinimalNormal i).2.2 K' hK'norm hK'le).resolve_left hK'ne
        ext y
        constructor
        · intro hy; exact hKle hy
        · rintro ⟨x, hx, rfl⟩
          rw [← hEq] at hx
          exact hx
  exact eq_coordSubgroup_of_isMinimalNormal hmin

private lemma finPi_card_eq_of_mulEquiv {s₁ s₂ : ℕ} {T₁ T₂ : Type*}
    [Group T₁] [Group.IsNonabelianSimple T₁] [Group T₂] [Group.IsNonabelianSimple T₂]
    (e : (Fin s₁ → T₁) ≃* (Fin s₂ → T₂)) : s₁ = s₂ := by
  choose f hf using map_coordSubgroup_exists e
  have hfinj : Function.Injective f := by
    intro i₁ i₂ h12
    apply coordSubgroup_injective (T := T₁)
    ext x
    have hmap_eq : (coordSubgroup (T := T₁) i₁).map e.toMonoidHom =
        (coordSubgroup (T := T₁) i₂).map e.toMonoidHom := by rw [hf i₁, hf i₂, h12]
    constructor
    · intro hx
      have : e x ∈ (coordSubgroup (T := T₁) i₂).map e.toMonoidHom := hmap_eq ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      exact e.injective hyx ▸ hy
    · intro hx
      have : e x ∈ (coordSubgroup (T := T₁) i₁).map e.toMonoidHom := hmap_eq.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      exact e.injective hyx ▸ hy
  choose g hg using map_coordSubgroup_exists e.symm
  have hginj : Function.Injective g := by
    intro j₁ j₂ h12
    apply coordSubgroup_injective (T := T₂)
    ext x
    have hmap_eq : (coordSubgroup (T := T₂) j₁).map e.symm.toMonoidHom =
        (coordSubgroup (T := T₂) j₂).map e.symm.toMonoidHom := by rw [hg j₁, hg j₂, h12]
    constructor
    · intro hx
      have : e.symm x ∈ (coordSubgroup (T := T₂) j₂).map e.symm.toMonoidHom :=
        hmap_eq ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      exact e.symm.injective hyx ▸ hy
    · intro hx
      have : e.symm x ∈ (coordSubgroup (T := T₂) j₁).map e.symm.toMonoidHom :=
        hmap_eq.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      exact e.symm.injective hyx ▸ hy
  have h1 : s₁ ≤ s₂ := by simpa using Fintype.card_le_of_injective f hfinj
  have h2 : s₂ ≤ s₁ := by simpa using Fintype.card_le_of_injective g hginj
  omega

/-- Every automorphism of `Fin s → T` (`T` nonabelian simple) permutes the `s` coordinate
factors, giving a homomorphism `MulAut (Fin s → T) →* Perm (Fin s)`. -/
private noncomputable def mulAutToPermCoord {s : ℕ} {T : Type*}
    [Group T] [Group.IsNonabelianSimple T] :
    MulAut (Fin s → T) →* Perm (Fin s) :=
  let f : MulAut (Fin s → T) → Fin s → Fin s := fun α i ↦
    Classical.choose (map_coordSubgroup_exists α i)
  have hf : ∀ α i, (coordSubgroup (T := T) i).map α.toMonoidHom = coordSubgroup (T := T) (f α i) :=
    fun α i ↦ Classical.choose_spec (map_coordSubgroup_exists α i)
  { toFun := fun α ↦
      { toFun := f α
        invFun := f α⁻¹
        left_inv := fun i ↦ by
          apply coordSubgroup_injective (T := T)
          rw [← hf α⁻¹ (f α i), ← hf α i, Subgroup.map_map]
          ext x
          simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa using hy
          · intro hx; exact ⟨x, hx, by simp⟩
        right_inv := fun i ↦ by
          apply coordSubgroup_injective (T := T)
          rw [← hf α (f α⁻¹ i), ← hf α⁻¹ i, Subgroup.map_map]
          ext x
          simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa using hy
          · intro hx; exact ⟨x, hx, by simp⟩ }
    map_one' := by
      ext i
      have h1 : f 1 i = i := coordSubgroup_injective (T := T) (by
        rw [← hf 1 i]
        ext x
        simp)
      exact congrArg Fin.val h1
    map_mul' := fun α β ↦ by
      ext i
      have hmul : f (α * β) i = f α (f β i) := coordSubgroup_injective (T := T) (by
        rw [← hf (α * β) i, ← hf α (f β i), ← hf β i, Subgroup.map_map]
        rfl)
      exact congrArg Fin.val hmul }

private lemma mulAutToPermCoord_spec {s : ℕ} {T : Type*}
    [Group T] [Group.IsNonabelianSimple T] (α : MulAut (Fin s → T)) (i : Fin s) :
    (coordSubgroup (T := T) i).map α.toMonoidHom =
      coordSubgroup (T := T) (mulAutToPermCoord α i) :=
  Classical.choose_spec (map_coordSubgroup_exists α i)

/-! ### Corollary `cor:onan` (O'Nan–Scott–Aschbacher) -/

/-- **Corollary `cor:onan` (O'Nan–Scott–Aschbacher).** Let `G` be a finite group acting faithfully
and primitively on a finite nontrivial set `Ω`. If `Subgroup.socle G` is isomorphic to a direct
power `Fin s → T` of a finite nonabelian simple group `T`, then `5 ^ s ≤ Nat.card Ω`. -/
theorem cor_onan {G : Type u} {Ω : Type v} {T : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Finite Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    [Group T] [Group.IsNonabelianSimple T]
    (hOS : ONanScottHyp.{u, v})
    {s : ℕ} (e : Subgroup.socle G ≃* (Fin s → T)) :
    5 ^ s ≤ Nat.card Ω := by
  obtain ⟨t, ht, _⟩ := hOS G Ω
  cases t with
  | holomorphAffine =>
    rw [MulAction.isOfONanScottType_holomorphAffine_iff] at ht
    have hcomm := ht.2.1
    cases s with
    | zero => exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
    | succ s' =>
      exfalso
      have hcomm' : IsMulCommutative (Fin (s' + 1) → T) := by
        refine ⟨⟨fun a b ↦ ?_⟩⟩
        have := hcomm.1.comm (e.symm a) (e.symm b)
        simpa using congrArg e this
      have hT : IsMulCommutative T := by
        refine ⟨⟨fun a b ↦ ?_⟩⟩
        have := congrFun (hcomm'.1.comm (fun _ ↦ a) (fun _ ↦ b)) 0
        simpa using this
      exact Group.IsNonabelianSimple.not_isMulCommutative hT
  | almostSimple =>
    rw [MulAction.isOfONanScottType_almostSimple_iff] at ht
    obtain ⟨S, hS⟩ := ht.1.exists_isAlmostSimpleSocle
    have hsoc : Subgroup.socle G = S := hS.socle_eq
    have : Group.IsNonabelianSimple S := hS.isNonabelianSimple
    let e₁ : (Fin 1 → S) ≃* Subgroup.socle G :=
      (MulEquiv.funUnique (Fin 1) S).trans (MulEquiv.subgroupCongr hsoc).symm
    have hs1 : s = 1 := (finPi_card_eq_of_mulEquiv (e₁.trans e)).symm
    subst hs1
    have : FaithfulSMul S Ω := ⟨fun h ↦ Subtype.ext (eq_of_smul_eq_smul h)⟩
    simpa using five_le_natCard_of_faithful_isNonabelianSimple (T := S) (Ω := Ω)
  | simpleDiagonal =>
    rw [MulAction.isOfONanScottType_simpleDiagonal_iff] at ht
    obtain ⟨_, k, R, hk, hR, hcard, eR, _⟩ := ht
    have hs : s = k := (finPi_card_eq_of_mulEquiv (eR.symm.trans e)).symm
    subst hs
    have h60 : 60 ≤ Nat.card R := TauCeti.sixty_le_natCard_of_isNonabelianSimple R
    rw [hcard]
    calc 5 ^ s ≤ 60 ^ (s - 1) := sixty_pow_sub_one_ge_five_pow hk
      _ ≤ Nat.card R ^ (s - 1) := Nat.pow_le_pow_left h60 _
  | compoundDiagonal =>
    rw [MulAction.isOfONanScottType_compoundDiagonal_iff] at ht
    obtain ⟨_, m, ℓ, d, R, H, G', hm, hℓ, hd, hR, ⟨eR⟩, hcard, _⟩ := ht
    have hs : s = m * ℓ := (finPi_card_eq_of_mulEquiv (eR.symm.trans e)).symm
    subst hs
    have h60 : 60 ≤ Nat.card R := TauCeti.sixty_le_natCard_of_isNonabelianSimple R
    rw [hcard, mul_comm m ℓ, pow_mul, mul_comm m (ℓ - 1), pow_mul]
    apply Nat.pow_le_pow_left
    calc 5 ^ ℓ ≤ 60 ^ (ℓ - 1) := sixty_pow_sub_one_ge_five_pow hℓ
      _ ≤ Nat.card R ^ (ℓ - 1) := Nat.pow_le_pow_left h60 _
  | holomorphSimple =>
    rw [MulAction.isOfONanScottType_holomorphSimple_iff] at ht
    obtain ⟨M, N, hM, hN, hMN, hMna, ⟨eMN⟩, _, _, hcard, hsoc, _⟩ := ht
    let eMNprod : M × N ≃* Subgroup.socle G :=
      MulAction.prodMulEquivSocle Ω hM hN hMN
    let e2 : (Fin 2 → M) ≃* Subgroup.socle G :=
      { toFun := fun f ↦ eMNprod (f 0, eMN (f 1))
        invFun := fun x ↦ fun i ↦ if i = 0 then (eMNprod.symm x).1 else eMN.symm (eMNprod.symm x).2
        left_inv := fun f ↦ by
          ext i
          fin_cases i <;> simp
        right_inv := fun x ↦ by
          simp
        map_mul' := fun f g ↦ by
          change eMNprod (f 0 * g 0, eMN (f 1 * g 1)) =
            eMNprod (f 0, eMN (f 1)) * eMNprod (g 0, eMN (g 1))
          rw [← map_mul, map_mul]
          rfl }
    have hs : s = 2 := (finPi_card_eq_of_mulEquiv (e2.trans e)).symm
    subst hs
    have h60 : 60 ≤ Nat.card M := TauCeti.sixty_le_natCard_of_isNonabelianSimple M
    rw [hcard]
    omega
  | holomorphCompound =>
    rw [MulAction.isOfONanScottType_holomorphCompound_iff] at ht
    obtain ⟨m, d, R, M, N, H, G', hm, hd, hR, hM, hN, hMN, ⟨eM⟩, ⟨eN⟩, hsoc, _, _, hcard, _⟩ := ht
    let eMNprod : M × N ≃* Subgroup.socle G :=
      MulAction.prodMulEquivSocle Ω hM hN hMN
    let eSplit : (Fin (m + m) → R) ≃* (Fin m → R) × (Fin m → R) :=
      { toFun := fun f ↦ (fun i ↦ f (Fin.castAdd m i), fun i ↦ f (Fin.natAdd m i))
        invFun := fun p i ↦
          if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
        left_inv := fun f ↦ by
          ext i
          by_cases h : i.val < m
          · simp [h, Fin.castAdd]
          · simp only [h, ↓reduceDIte, Fin.natAdd]
            have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (m + m)) = i :=
              Fin.ext (by simp only; omega)
            rw [hidx]
        right_inv := fun p ↦ by
          ext i
          · simp [Fin.castAdd]
          · have hnot : ¬ (m + i.val < m) := by omega
            simp [Fin.natAdd, hnot]
        map_mul' := fun f g ↦ by ext i <;> rfl }
    let e2m : (Fin (m + m) → R) ≃* Subgroup.socle G :=
      (eSplit.trans (MulEquiv.prodCongr eM.symm eN.symm)).trans eMNprod
    have hs : s = m + m := (finPi_card_eq_of_mulEquiv (e2m.trans e)).symm
    subst hs
    have h60 : 60 ≤ Nat.card R := TauCeti.sixty_le_natCard_of_isNonabelianSimple R
    rw [hcard, show m + m = 2 * m by omega, pow_mul]
    exact Nat.pow_le_pow_left (by omega : 5 ^ 2 ≤ Nat.card R) m
  | productAction =>
    rw [MulAction.isOfONanScottType_productAction_iff] at ht
    obtain ⟨_, _, k, d, R, H, G', hk, hd, hR, ⟨eR⟩, hcard, hHprim, hHas, ⟨eHR⟩, _⟩ := ht
    have hs : s = k := (finPi_card_eq_of_mulEquiv (eR.symm.trans e)).symm
    subst hs
    have : IsSimpleGroup (Subgroup.socle H) := by
      obtain ⟨r, hr⟩ := exists_ne (1 : R)
      have : Nontrivial (Subgroup.socle H) :=
        ⟨⟨eHR.symm r, eHR.symm 1, fun h ↦ hr (eHR.symm.injective h)⟩⟩
      refine ⟨fun K hK ↦ ?_⟩
      have hKmap : (K.map eHR.toMonoidHom).Normal := hK.map eHR.toMonoidHom eHR.surjective
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.map eHR.toMonoidHom) with hbot | htop
      · left
        ext x
        simp only [Subgroup.mem_bot]
        refine ⟨fun hx ↦ ?_, by rintro rfl; exact one_mem _⟩
        have hmem : eHR x ∈ (⊥ : Subgroup R) := hbot ▸ ⟨x, hx, rfl⟩
        exact eHR.injective (by simpa using Subgroup.mem_bot.mp hmem)
      · right
        ext x
        simp only [Subgroup.mem_top, iff_true]
        obtain ⟨y, hy, hyx⟩ : eHR x ∈ K.map eHR.toMonoidHom := htop ▸ Subgroup.mem_top _
        exact eHR.injective hyx ▸ hy
    have : Group.IsNonabelianSimple (Subgroup.socle H) := by
      refine ⟨fun hcomm ↦ Group.IsNonabelianSimple.not_isMulCommutative (G := R) ?_⟩
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      have := hcomm.1.comm (eHR.symm a) (eHR.symm b)
      simpa using congrArg eHR this
    have : FaithfulSMul (Subgroup.socle H) (Fin d) :=
      ⟨fun h ↦ Subtype.ext (eq_of_smul_eq_smul h)⟩
    have hd5 : 5 ≤ d := by
      simpa using five_le_natCard_of_faithful_isNonabelianSimple
        (T := Subgroup.socle H) (Ω := Fin d)
    rw [hcard]
    exact Nat.pow_le_pow_left hd5 s
  | twistedWreath =>
    rw [MulAction.isOfONanScottType_twistedWreath_iff] at ht
    obtain ⟨_, _, k, R, P, act, hk, hR, ⟨eR⟩, hcard, _⟩ := ht
    have hs : s = k := (finPi_card_eq_of_mulEquiv (eR.symm.trans e)).symm
    subst hs
    have h60 : 60 ≤ Nat.card R := TauCeti.sixty_le_natCard_of_isNonabelianSimple R
    rw [hcard]
    exact Nat.pow_le_pow_left (by omega : 5 ≤ Nat.card R) s

/-! ### Lemma `lem:prim-topquotient` -/

/-- Conjugation action of `G` on `Subgroup.socle G ≃* (Fin s → T)` induces a homomorphism
`G →* MulAut (Fin s → T)`. -/
private def conjSocleAut {G T : Type*} [Group G] [Group T] {s : ℕ}
    (e : Subgroup.socle G ≃* (Fin s → T)) : G →* MulAut (Fin s → T) where
  toFun g :=
    { toFun := fun f ↦
        e ⟨g * (e.symm f : G) * g⁻¹,
          Subgroup.instNormalSocle.conj_mem (e.symm f : G) (e.symm f).2 g⟩
      invFun := fun f ↦
        e ⟨g⁻¹ * (e.symm f : G) * g, by
          simpa using Subgroup.instNormalSocle.conj_mem (e.symm f : G) (e.symm f).2 g⁻¹⟩
      left_inv := fun f ↦ by
        apply e.symm.injective
        apply Subtype.ext
        simp [mul_assoc]
      right_inv := fun f ↦ by
        apply e.symm.injective
        apply Subtype.ext
        simp [mul_assoc]
      map_mul' := fun a b ↦ by
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        simp only [Subgroup.coe_mul, map_mul]
        group }
  map_one' := by
    ext f i
    simp
  map_mul' g₁ g₂ := by
    ext f i
    dsimp [MulAut.mul_apply]
    apply congrFun
    apply congrArg e
    apply Subtype.ext
    simp only [MulEquiv.symm_apply_apply]
    group

/-- For `G` acting faithfully and primitively with nonabelian socle `Soc(G) ≃* (Fin s → T)`,
the quotient `G ⧸ Soc(G)` cannot surject onto `Alt(k)` when `s < k` and `5 ≤ k`. -/
private lemma socle_not_le_ker_of_nonabelian {G : Type*} {T : Type u} [Group G]
    [Group T] [Finite T] [Group.IsNonabelianSimple T] {s k : ℕ}
    (hSchreier : SchreierHyp.{u})
    (e : Subgroup.socle G ≃* (Fin s → T)) (hk : 5 ≤ k) (hsk : s < k)
    (φ : G →* alternatingGroup (Fin k)) (hφ : Function.Surjective φ)
    (hcent : Subgroup.centralizer (Subgroup.socle G : Set G) = ⊥) :
    ¬ Subgroup.socle G ≤ φ.ker := by
  intro hle
  let π : G →* Perm (Fin s) := mulAutToPermCoord.comp (conjSocleAut e)
  let P : Subgroup G := π.ker
  have : P.Normal := π.normal_ker
  have hPnorm : (P.map φ).Normal := π.normal_ker.map φ hφ
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P.map φ) with hbot | htop
  · have hPle : P ≤ φ.ker := by
      intro g hg
      have : φ g ∈ (⊥ : Subgroup (alternatingGroup (Fin k))) := hbot ▸ ⟨g, hg, rfl⟩
      exact Subgroup.mem_bot.mp this
    let ψ : G ⧸ P →* alternatingGroup (Fin k) := QuotientGroup.lift P φ hPle
    have hψ : Function.Surjective ψ := by
      intro y
      obtain ⟨g, rfl⟩ := hφ y
      exact ⟨QuotientGroup.mk g, rfl⟩
    have hcard_le : Nat.card (alternatingGroup (Fin k)) ≤ Nat.card (G ⧸ P) :=
      Nat.card_le_card_of_surjective ψ hψ
    have hcard_gp : Nat.card (G ⧸ P) = Nat.card π.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv
    have hcard_rng : Nat.card π.range ≤ Nat.card (Perm (Fin s)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hcard_alt : Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 :=
      natCard_alternatingGroup (by omega)
    have hcard_perm : Nat.card (Perm (Fin s)) = s.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have hlt := factorial_lt_half_factorial_of_lt (by omega) hsk
    omega
  · let resAut : P →* (Fin s → MulAut T) :=
      { toFun := fun g i ↦
          let α := conjSocleAut e g.1
          have hαi : (coordSubgroup (T := T) i).map α.toMonoidHom = coordSubgroup (T := T) i := by
            have hspec := mulAutToPermCoord_spec α i
            have hg1 : mulAutToPermCoord α = 1 := g.2
            simpa [hg1] using hspec
          { toFun := fun t ↦ (coordMulEquiv i).symm ⟨α (coordMulEquiv i t).1,
              hαi.le ⟨(coordMulEquiv i t).1, (coordMulEquiv i t).2, rfl⟩⟩
            invFun := fun t ↦ (coordMulEquiv i).symm ⟨α.symm (coordMulEquiv i t).1, by
              have hinv : α (α.symm (coordMulEquiv i t).1) ∈
                  (coordSubgroup (T := T) i).map α.toMonoidHom :=
                hαi.ge (by simp)
              obtain ⟨y, hy, hyx⟩ := hinv
              exact (α.injective hyx) ▸ hy⟩
            left_inv := fun t ↦ by
              apply (coordMulEquiv i).injective
              apply Subtype.ext
              simp
            right_inv := fun t ↦ by
              apply (coordMulEquiv i).injective
              apply Subtype.ext
              simp
            map_mul' := fun a b ↦ by
              apply (coordMulEquiv i).injective
              apply Subtype.ext
              simp [map_mul] }
        map_one' := by
          ext i t
          simp [conjSocleAut]
        map_mul' := fun g₁ g₂ ↦ by
          ext i t
          dsimp
          simp [map_mul] }
    let toOut : P →* (Fin s → MulAut.OutAut T) :=
      { toFun := fun g i ↦ QuotientGroup.mk (resAut g i)
        map_one' := by ext i; simp
        map_mul' := fun g₁ g₂ ↦ by ext i; simp }
    have hker_le : toOut.ker ≤ (Subgroup.socle G).subgroupOf P := by
      intro g hg
      have hinner : ∀ i : Fin s, ∃ t : T, resAut g i = MulAut.conj t := by
        intro i
        have hi : (QuotientGroup.mk (resAut g i) : MulAut.OutAut T) = 1 := congrFun hg i
        rw [QuotientGroup.eq_one_iff] at hi
        obtain ⟨t, ht⟩ := hi
        exact ⟨t, ht.symm⟩
      choose f hf using hinner
      let s₀ : Subgroup.socle G := e.symm f
      have hcomm : (s₀ : G)⁻¹ * g.1 ∈ Subgroup.centralizer (Subgroup.socle G : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro x hx
        have heq : conjSocleAut e g.1 (e ⟨x, hx⟩) = f * e ⟨x, hx⟩ * f⁻¹ := by
          have hcoord : ∀ j : Fin s,
              conjSocleAut e g.1 (coordMulEquiv j (e ⟨x, hx⟩ j)).1 =
                f * (coordMulEquiv j (e ⟨x, hx⟩ j)).1 * f⁻¹ := by
            intro j
            ext l
            by_cases hlj : l = j
            · subst hlj
              have hres := congrArg (fun (β : MulAut T) ↦ β (e ⟨x, hx⟩ l)) (hf l)
              simpa [resAut, coordMulEquiv, MulAut.conj_apply] using hres
            · have hmem : conjSocleAut e g.1 (coordMulEquiv j (e ⟨x, hx⟩ j)).1 ∈
                  coordSubgroup (T := T) j := by
                have hspec := mulAutToPermCoord_spec (conjSocleAut e g.1) j
                have hg1 : mulAutToPermCoord (conjSocleAut e g.1) = 1 := g.2
                rw [hg1, Perm.one_apply] at hspec
                exact hspec.le ⟨_, (coordMulEquiv j (e ⟨x, hx⟩ j)).2, rfl⟩
              have hleft : conjSocleAut e g.1 (coordMulEquiv j (e ⟨x, hx⟩ j)).1 l = 1 :=
                hmem l hlj
              have hright : (coordMulEquiv j (e ⟨x, hx⟩ j)).1 l = 1 :=
                (coordMulEquiv j (e ⟨x, hx⟩ j)).2 l hlj
              simp [hleft, hright]
          have hprod : e ⟨x, hx⟩ =
              ((List.finRange s).map fun j ↦ (coordMulEquiv j (e ⟨x, hx⟩ j)).1).prod := by
            have hlist : ∀ (L : List (Fin s)) (l : Fin s), L.Nodup →
                (L.map fun j ↦ (coordMulEquiv j (e ⟨x, hx⟩ j)).1).prod l =
                  if l ∈ L then e ⟨x, hx⟩ l else 1 := by
              intro L l hnd
              induction L with
              | nil => simp
              | cons a L ih =>
                rw [List.nodup_cons] at hnd
                simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih hnd.2, List.mem_cons]
                by_cases hla : l = a
                · subst hla
                  simp [hnd.1, coordMulEquiv]
                · have ha1 : (coordMulEquiv a (e ⟨x, hx⟩ a)).1 l = 1 :=
                    (coordMulEquiv a (e ⟨x, hx⟩ a)).2 l hla
                  simp [hla, ha1]
            ext l
            rw [hlist (List.finRange s) l (List.nodup_finRange s)]
            simp
          rw [hprod, map_list_prod, List.map_map]
          have hmulprod : ∀ (L : List (Fin s)) (u : Fin s → (Fin s → T)),
              (L.map fun j ↦ f * u j * f⁻¹).prod = f * (L.map u).prod * f⁻¹ := by
            intro L u
            induction L with
            | nil => simp
            | cons a L ih =>
              simp only [List.map_cons, List.prod_cons, ih]
              group
          have hcomp : (fun j : Fin s ↦ (conjSocleAut e g.1) (coordMulEquiv j (e ⟨x, hx⟩ j)).1) =
              fun j ↦ f * (coordMulEquiv j (e ⟨x, hx⟩ j)).1 * f⁻¹ := funext hcoord
          change (List.map (fun j ↦ (conjSocleAut e g.1) (coordMulEquiv j (e ⟨x, hx⟩ j)).1)
            (List.finRange s)).prod = _
          rw [hcomp, hmulprod]
        have hgx : g.1 * x * g.1⁻¹ = (s₀ : G) * x * (s₀ : G)⁻¹ := by
          have := congrArg (fun z ↦ (e.symm z : G)) heq
          simpa [conjSocleAut, s₀] using this
        have h1 : (s₀ : G)⁻¹ * (g.1 * x * g.1⁻¹) * g.1 =
            (s₀ : G)⁻¹ * ((s₀ : G) * x * (s₀ : G)⁻¹) * g.1 := by
          rw [hgx]
        simpa [mul_assoc] using h1.symm
      have h1 : (s₀ : G)⁻¹ * g.1 = 1 := Subgroup.mem_bot.mp (hcent ▸ hcomm)
      have hgs : g.1 = (s₀ : G) := by
        have := congrArg ((s₀ : G) * ·) h1
        simpa [mul_assoc] using this
      change g.1 ∈ Subgroup.socle G
      rw [hgs]
      exact s₀.2
    have hker_le_phi : toOut.ker ≤ (φ.comp P.subtype).ker := fun g hg ↦ hle (hker_le hg)
    have hsurjP : Function.Surjective (φ.comp P.subtype) := by
      intro y
      obtain ⟨g, hg, rfl⟩ : y ∈ P.map φ := htop ▸ Subgroup.mem_top y
      exact ⟨⟨g, hg⟩, rfl⟩
    let ψ : toOut.range →* alternatingGroup (Fin k) :=
      (QuotientGroup.lift toOut.ker (φ.comp P.subtype) hker_le_phi).comp
        (QuotientGroup.quotientKerEquivRange toOut).symm.toMonoidHom
    have hψ : Function.Surjective ψ := by
      intro y
      obtain ⟨g, rfl⟩ := hsurjP y
      refine ⟨⟨toOut g, g, rfl⟩, ?_⟩
      change QuotientGroup.lift toOut.ker (φ.comp P.subtype) hker_le_phi
        ((QuotientGroup.quotientKerEquivRange toOut).symm ⟨toOut g, g, rfl⟩) = φ g.1
      have hmk : (QuotientGroup.quotientKerEquivRange toOut).symm ⟨toOut g, g, rfl⟩ =
          QuotientGroup.mk g := by
        apply (QuotientGroup.quotientKerEquivRange toOut).injective
        rw [MulEquiv.apply_symm_apply]
        rfl
      rw [hmk]
      rfl
    have : Group.IsSolvable (MulAut.OutAut T) :=
      hSchreier T
    have : Group.IsSolvable (Fin s → MulAut.OutAut T) := by
      obtain ⟨n, hn⟩ := ‹Group.IsSolvable (MulAut.OutAut T)›
      have hproj : ∀ m (f : Fin s → MulAut.OutAut T),
          f ∈ Subgroup.derivedSeries (Fin s → MulAut.OutAut T) m →
          ∀ i, f i ∈ Subgroup.derivedSeries (MulAut.OutAut T) m := by
        intro m
        induction m with
        | zero => intro _ _ _; exact Subgroup.mem_top _
        | succ m ih =>
          intro f hf i
          rw [Subgroup.derivedSeries_succ] at hf ⊢
          have hle : ⁅Subgroup.derivedSeries (Fin s → MulAut.OutAut T) m,
              Subgroup.derivedSeries (Fin s → MulAut.OutAut T) m⁆ ≤
            (⁅Subgroup.derivedSeries (MulAut.OutAut T) m,
              Subgroup.derivedSeries (MulAut.OutAut T) m⁆).comap
              (Pi.evalMonoidHom (fun _ : Fin s ↦ MulAut.OutAut T) i) := by
            rw [Subgroup.commutator_le]
            intro x hx y hy
            exact Subgroup.commutator_mem_commutator (ih x hx i) (ih y hy i)
          exact hle hf
      refine ⟨n, ?_⟩
      ext f
      simp only [Subgroup.mem_bot]
      exact ⟨fun hf ↦ funext fun i ↦ Subgroup.mem_bot.mp (hn ▸ hproj n f hf i),
        by rintro rfl; exact one_mem _⟩
    have hsolvAlt : Group.IsSolvable (alternatingGroup (Fin k)) :=
      Group.isSolvable_of_surjective hψ
    exact not_isSolvable_alternatingGroup hk hsolvAlt

/-- **Lemma `lem:prim-topquotient`.** Let `G` be a finite group acting faithfully and primitively
on a finite set `Ω`, and let `φ : G →* Alt(k)` be a surjective homomorphism with `9 ≤ k` and
`Nat.card Ω < 2 ^ (k - 2)` (i.e. `k > max(8, 2 + log₂ |Ω|)`). Then `φ` is bijective (so
`G ≃* Alt(k)`). -/
theorem lem_prim_topquotient {G : Type u} {Ω : Type v} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Finite Ω] [IsPreprimitive G Ω]
    (hOS : ONanScottHyp.{u, v}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    {k : ℕ} (hk : 9 ≤ k)
    (hcard : Nat.card Ω < 2 ^ (k - 2)) (φ : G →* alternatingGroup (Fin k))
    (hφ : Function.Surjective φ) : Function.Bijective φ := by
  have : Nontrivial Ω := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton G :=
      ⟨fun _ _ ↦ eq_of_smul_eq_smul (α := Ω) fun _ ↦ Subsingleton.elim _ _⟩
    have : Subsingleton (alternatingGroup (Fin k)) := hφ.subsingleton
    exact not_isSolvable_alternatingGroup (by omega : 5 ≤ k) inferInstance
  have hnotSolvAlt : ¬ Group.IsSolvable (alternatingGroup (Fin k)) :=
    not_isSolvable_alternatingGroup (by omega)
  have : IsSimpleGroup (alternatingGroup (Fin k)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  obtain ⟨t, ht, _⟩ := hOS G Ω
  by_cases hHA : t = .holomorphAffine
  · subst hHA
    rw [MulAction.isOfONanScottType_holomorphAffine_iff] at ht
    obtain ⟨_, _, _, p, s, hp, hs, hΩcard, _, G₀, _, ⟨eG, _, _⟩⟩ := ht
    let φ' : AffineGeneralLinearGroup.semidirectSubgroup G₀ →* alternatingGroup (Fin k) :=
      φ.comp eG.symm.toMonoidHom
    have hφ' : Function.Surjective φ' := hφ.comp eG.symm.surjective
    let lin : AffineGeneralLinearGroup.semidirectSubgroup G₀ →* G₀ :=
      { toFun := fun g ↦ ⟨g.1.linear, g.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hlin_surj : Function.Surjective lin := fun ⟨A, hA⟩ ↦
      ⟨⟨⟨0, A⟩, hA⟩, rfl⟩
    have hker_comm : IsMulCommutative lin.ker := by
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      apply Subtype.ext
      apply Subtype.ext
      have ha : a.1.1.linear = 1 := congrArg Subtype.val a.2
      have hb : b.1.1.linear = 1 := congrArg Subtype.val b.2
      ext
      · simp [AffineGeneralLinearGroup.mul_translation, ha, hb, add_comm]
      · simp [AffineGeneralLinearGroup.mul_linear, ha, hb]
    have hker_le : lin.ker ≤ φ'.ker := by
      have hnorm : (lin.ker.map φ').Normal := lin.normal_ker.map φ' hφ'
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (lin.ker.map φ') with hbot | htop
      · intro g hg
        exact Subgroup.mem_bot.mp (hbot ▸ ⟨g, hg, rfl⟩)
      · exfalso
        have : IsMulCommutative (alternatingGroup (Fin k)) := by
          refine ⟨⟨fun a b ↦ ?_⟩⟩
          obtain ⟨ga, hga, rfl⟩ : a ∈ lin.ker.map φ' := htop ▸ Subgroup.mem_top a
          obtain ⟨gb, hgb, rfl⟩ : b ∈ lin.ker.map φ' := htop ▸ Subgroup.mem_top b
          have h1 : ga * gb = gb * ga := congrArg Subtype.val (hker_comm.1.comm ⟨ga, hga⟩ ⟨gb, hgb⟩)
          rw [← map_mul, h1, map_mul]
        exact hnotSolvAlt inferInstance
    let ψ : G₀ →* alternatingGroup (Fin k) :=
      (QuotientGroup.lift lin.ker φ' hker_le).comp
        (QuotientGroup.quotientKerEquivOfSurjective lin hlin_surj).symm.toMonoidHom
    have hψ : Function.Surjective ψ := by
      intro y
      obtain ⟨g, rfl⟩ := hφ' y
      refine ⟨lin g, ?_⟩
      change QuotientGroup.lift lin.ker φ' hker_le
        ((QuotientGroup.quotientKerEquivOfSurjective lin hlin_surj).symm (lin g)) = φ' g
      have hmk : (QuotientGroup.quotientKerEquivOfSurjective lin hlin_surj).symm (lin g) =
          QuotientGroup.mk g := by
        apply (QuotientGroup.quotientKerEquivOfSurjective lin hlin_surj).injective
        rw [MulEquiv.apply_symm_apply]
        rfl
      rw [hmk]
      rfl
    have hks : k ≤ s + 2 := hGL hp hk G₀ ψ hψ
    have hpow : 2 ^ (k - 2) ≤ p ^ s := by
      calc 2 ^ (k - 2) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ p ^ s := Nat.pow_le_pow_left hp.two_le s
    omega
  · obtain ⟨s, hspos, T, hTg, hTf, hTs, ⟨e⟩⟩ :=
      MulAction.exists_socle_mulEquiv_finPi_simple (G := G) Ω
    have hdic := MulAction.quasiprimitive_socle_dichotomy (G := G) (Ω := Ω)
    have hnonab_branch :
        ¬ Group.IsSolvable (Subgroup.socle G) ∧ Group.IsPerfect (Subgroup.socle G) ∧
          Subgroup.center (Subgroup.socle G) = ⊥ ∧ Subgroup.solvableRadical G = ⊥ ∧
          Subgroup.centralizer (Subgroup.socle G : Set G) = ⊥ := by
      rcases hdic with ⟨haff, _⟩ | ⟨hnon, _⟩
      · exfalso
        obtain ⟨_, _, _, p, d, hp, hd, ⟨eab⟩, _, _⟩ := haff
        have hcomm : IsMulCommutative (Subgroup.socle G) := by
          refine ⟨⟨fun a b ↦ eab.injective ?_⟩⟩
          rw [map_mul, map_mul, mul_comm]
        cases t with
        | holomorphAffine => exact hHA rfl
        | almostSimple =>
          rw [MulAction.isOfONanScottType_almostSimple_iff] at ht
          obtain ⟨S, hS⟩ := ht.1.exists_isAlmostSimpleSocle
          have : Group.IsNonabelianSimple S := hS.isNonabelianSimple
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := S) (hS.socle_eq ▸ hcomm)
        | simpleDiagonal =>
          rw [MulAction.isOfONanScottType_simpleDiagonal_iff] at ht
          obtain ⟨_, m, R, hm, hR, _, eR, _⟩ := ht
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := R) ⟨⟨fun (a b : R) ↦ by
            have := congrFun (congrArg eR (hcomm.1.comm (eR.symm fun _ ↦ a) (eR.symm fun _ ↦ b)))
              ⟨0, by omega⟩
            simpa using this⟩⟩
        | compoundDiagonal =>
          rw [MulAction.isOfONanScottType_compoundDiagonal_iff] at ht
          obtain ⟨_, m, ℓ, _, R, _, _, hm, hℓ, _, hR, ⟨eR⟩, _⟩ := ht
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := R) ⟨⟨fun (a b : R) ↦ by
            have := congrFun (congrArg eR (hcomm.1.comm (eR.symm fun _ ↦ a) (eR.symm fun _ ↦ b)))
              ⟨0, Nat.mul_pos (by omega) (by omega)⟩
            simpa using this⟩⟩
        | holomorphSimple =>
          rw [MulAction.isOfONanScottType_holomorphSimple_iff] at ht
          obtain ⟨M, _, _, _, _, hM, _, _, _, _, hsoc, _⟩ := ht
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := M) ⟨⟨fun (a b : M) ↦ by
            have hle : M ≤ Subgroup.socle G := hsoc ▸ le_sup_left
            have hcm := hcomm.1.comm ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩
            exact Subtype.ext (congrArg (fun x : Subgroup.socle G ↦ (x : G)) hcm)⟩⟩
        | holomorphCompound =>
          rw [MulAction.isOfONanScottType_holomorphCompound_iff] at ht
          obtain ⟨m, _, R, M, _, _, _, hm, _, hR, _, _, _, ⟨eM⟩, _, hsoc, _⟩ := ht
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := R) ⟨⟨fun (a b : R) ↦ by
            have hle : M ≤ Subgroup.socle G := hsoc ▸ le_sup_left
            have hcm := hcomm.1.comm ⟨(eM.symm fun _ ↦ a).1, hle (eM.symm fun _ ↦ a).2⟩
              ⟨(eM.symm fun _ ↦ b).1, hle (eM.symm fun _ ↦ b).2⟩
            have hMcomm : (eM.symm fun _ ↦ a) * (eM.symm fun _ ↦ b) =
                (eM.symm fun _ ↦ b) * (eM.symm fun _ ↦ a) :=
              Subtype.ext (congrArg (fun x : Subgroup.socle G ↦ (x : G)) hcm)
            have := congrFun (congrArg eM hMcomm) ⟨0, by omega⟩
            simpa using this⟩⟩
        | productAction =>
          rw [MulAction.isOfONanScottType_productAction_iff] at ht
          obtain ⟨_, _, m, _, R, _, _, hm, _, hR, ⟨eR⟩, _⟩ := ht
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := R) ⟨⟨fun (a b : R) ↦ by
            have := congrFun (congrArg eR (hcomm.1.comm (eR.symm fun _ ↦ a) (eR.symm fun _ ↦ b)))
              ⟨0, by omega⟩
            simpa using this⟩⟩
        | twistedWreath =>
          rw [MulAction.isOfONanScottType_twistedWreath_iff] at ht
          obtain ⟨_, _, m, R, _, _, hm, hR, ⟨eR⟩, _⟩ := ht
          exact Group.IsNonabelianSimple.not_isMulCommutative (G := R) ⟨⟨fun (a b : R) ↦ by
            have := congrFun (congrArg eR (hcomm.1.comm (eR.symm fun _ ↦ a) (eR.symm fun _ ↦ b)))
              ⟨0, by omega⟩
            simpa using this⟩⟩
      · exact hnon
    have : Group.IsNonabelianSimple T := by
      refine ⟨fun hTcomm ↦ hnonab_branch.1 ?_⟩
      have : IsMulCommutative (Subgroup.socle G) := by
        refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
        rw [map_mul, map_mul]
        ext i
        exact hTcomm.1.comm (e a i) (e b i)
      exact inferInstance
    have h5s : 5 ^ s ≤ Nat.card Ω := cor_onan hOS e
    have hsk : s < k := by
      by_contra hge
      push Not at hge
      have h1 : 2 ^ (k - 2) < 5 ^ s := by
        calc 2 ^ (k - 2) < 5 ^ k := by
              calc 2 ^ (k - 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
                _ < 5 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
          _ ≤ 5 ^ s := Nat.pow_le_pow_right (by decide) hge
      omega
    have hnotle : ¬ Subgroup.socle G ≤ φ.ker :=
      socle_not_le_ker_of_nonabelian hSchreier e (by omega) hsk φ hφ hnonab_branch.2.2.2.2
    refine ⟨(MonoidHom.ker_eq_bot_iff φ).mp ?_, hφ⟩
    by_contra hker_ne
    have hexM : ∃ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M ∧ M ≤ φ.ker := by
      have hex : ∃ n, ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≤ φ.ker ∧ Nat.card K = n :=
        ⟨Nat.card φ.ker, φ.ker, φ.normal_ker, hker_ne, le_rfl, rfl⟩
      classical
      let n := Nat.find hex
      obtain ⟨M, hMnorm, hMne, hMle, hMcard⟩ := Nat.find_spec hex
      refine ⟨M, ⟨hMnorm, hMne, fun K hK hKle ↦ ?_⟩, hMle⟩
      by_cases hKbot : K = ⊥
      · exact Or.inl hKbot
      · refine Or.inr ?_
        have hcard_le : Nat.card K ≤ n := by
          dsimp only [n]
          rw [← hMcard]
          exact Nat.card_le_card_of_injective
            (Subgroup.inclusion hKle) (Subgroup.inclusion_injective hKle)
        have hcard_ge : n ≤ Nat.card K := Nat.find_min' hex ⟨K, hK, hKbot, hKle.trans hMle, rfl⟩
        have hcard_eq : Nat.card K = Nat.card M := by omega
        have : Fintype K := Fintype.ofFinite K
        have : Fintype M := Fintype.ofFinite M
        have hle_fin : (K : Set G) ⊆ (M : Set G) := hKle
        have hcard_fin : Fintype.card K = Fintype.card M := by
          simpa [Nat.card_eq_fintype_card] using hcard_eq
        exact le_antisymm hKle fun m hm ↦ by
          have hbij : Function.Bijective (Subgroup.inclusion hKle) :=
            (Fintype.bijective_iff_injective_and_card _).mpr
              ⟨Subgroup.inclusion_injective hKle, hcard_fin⟩
          obtain ⟨k, hk⟩ := hbij.2 ⟨m, hm⟩
          have hkm : (k : G) = m := congrArg Subtype.val hk
          exact hkm ▸ k.2
    obtain ⟨M, hM, hMle⟩ := hexM
    have hMsocle : M ≤ Subgroup.socle G := Subgroup.le_socle_of_isMinimalNormal hM
    by_cases hMeq : M = Subgroup.socle G
    · exact hnotle (hMeq ▸ hMle)
    · have hexN : ∃ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N ∧ N ≠ M := by
        by_contra hall
        push Not at hall
        apply hMeq
        refine le_antisymm hMsocle ?_
        exact sSup_le fun K hK ↦ (hall K hK).le
      obtain ⟨N, hN, hNM⟩ := hexN
      have hNreg : IsRegular N Ω := by
        have hcentM : N ≤ Subgroup.centralizer (M : Set G) :=
          (MulAction.centralizer_eq_of_isMinimalNormal_of_ne Ω hM hN hNM.symm) ▸ le_rfl
        have hq : IsQuasiPreprimitive G Ω := inferInstance
        have : M.Normal := hM.1
        have : N.Normal := hN.1
        have hMfix : fixedPoints (M : Subgroup G) Ω ≠ Set.univ := by
          intro huniv
          apply hM.2.1
          ext m
          simp only [Subgroup.mem_bot]
          refine ⟨fun hm ↦ eq_of_smul_eq_smul (α := Ω) fun ω ↦ ?_, by rintro rfl; exact one_mem _⟩
          have hω : ω ∈ fixedPoints (M : Subgroup G) Ω := huniv.symm ▸ Set.mem_univ ω
          simpa using hω ⟨m, hm⟩
        have hNfix : fixedPoints (N : Subgroup G) Ω ≠ Set.univ := by
          intro huniv
          apply hN.2.1
          ext m
          simp only [Subgroup.mem_bot]
          refine ⟨fun hm ↦ eq_of_smul_eq_smul (α := Ω) fun ω ↦ ?_, by rintro rfl; exact one_mem _⟩
          have hω : ω ∈ fixedPoints (N : Subgroup G) Ω := huniv.symm ▸ Set.mem_univ ω
          simpa using hω ⟨m, hm⟩
        have : IsPretransitive M Ω := hq.isPretransitive_of_normal hMfix
        have : IsPretransitive N Ω := hq.isPretransitive_of_normal hNfix
        exact (MulAction.isRegular_of_isPretransitive_of_le_centralizer hcentM).2
      have hNcard : Nat.card N = Nat.card Ω := by
        obtain ⟨ω₀⟩ := hNreg.1
        exact Nat.card_congr (Equiv.ofBijective (fun n : N ↦ n • ω₀)
          ⟨hNreg.2.2.smul_left_injective ω₀, fun ω ↦ hNreg.2.1.exists_smul_eq ω₀ ω⟩)
      have hsoc_eq : Subgroup.socle G = M ⊔ N := by
        let eMN := MulAction.prodMulEquivSocle Ω hM hN hNM.symm
        ext g
        constructor
        · intro hg
          let p := eMN.symm ⟨g, hg⟩
          have hp : (p.1 : G) * (p.2 : G) = g := by
            have h1 : (eMN p : G) = g := congrArg Subtype.val (eMN.apply_symm_apply ⟨g, hg⟩)
            rwa [MulAction.prodMulEquivSocle_apply] at h1
          rw [← hp]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)
        · exact fun hg ↦ sup_le hMsocle (Subgroup.le_socle_of_isMinimalNormal hN) hg
      have hNnotle : ¬ N ≤ φ.ker := fun hNle ↦
        hnotle (hsoc_eq ▸ sup_le hMle hNle)
      have hNmap_norm : (N.map φ).Normal := hN.1.map φ hφ
      have hNmap_ne : N.map φ ≠ ⊥ := by
        intro hbot
        apply hNnotle
        intro n hn
        exact Subgroup.mem_bot.mp (hbot ▸ ⟨n, hn, rfl⟩)
      have hNmap_top : N.map φ = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map φ)).resolve_left hNmap_ne
      have hsurjN : Function.Surjective (φ.comp N.subtype) := by
        intro y
        obtain ⟨n, hn, rfl⟩ : y ∈ N.map φ := hNmap_top ▸ Subgroup.mem_top y
        exact ⟨⟨n, hn⟩, rfl⟩
      have hcard_alt_le : Nat.card (alternatingGroup (Fin k)) ≤ Nat.card N :=
        Nat.card_le_card_of_surjective _ hsurjN
      have hcard_alt : Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 :=
        natCard_alternatingGroup (by omega)
      have hlt := two_pow_sub_two_lt_half_factorial hk
      omega

end Papers.arxiv_1512_03547
