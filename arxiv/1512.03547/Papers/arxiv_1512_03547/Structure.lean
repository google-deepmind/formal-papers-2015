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
public import Mathlib.Data.Finset.Powerset
import Papers.arxiv_1512_03547.Unaffected
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Sections 8.4–8.5: The Main Structure Theorem

Sections 8.4–8.5 (`main.tex:5057–5223`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `thm_altquotient_sandwich`: Theorem `thm:altquotient` (a) — for a giant representation
  `φ : G →* Sym(k)` with `9 ≤ k` and every `G`-orbit of size `n₀` with `n₀ ^ 2 ≤ 2 ^ k`, every
  `x : Ω` admits a unique subset `T(x) ⊆ Fin k` with `|T(x)| < k / 4` satisfying
  `Alt(k)_(T(x)) ≤ φ(G_x) ≤ Sym(k)_{T(x)}`.
- `standardSubset`, `standardSubset_spec`, `standardSubset_unique`, `standardSubset_smul`:
  the canonical subset `T(x)` and its `G`-equivariance `T(g • x) = (T(x)).image (φ g)`.
- `thm_altquotient_affected_iff`: Theorem `thm:altquotient` (b) — `IsAffected φ x ↔ 1 ≤ #(T x)`.
- `thm_altquotient_orbit_card`: Theorem `thm:altquotient` (c) — `#(T y) = #(T x)` on each orbit.
- `thm_altquotient_unaffected`: Theorem `thm:altquotient` (d) — `Alt(k) ≤ φ(G_(D))`.
- `thm_altquotient_johnson`: Theorem `thm:altquotient` (e) — the map `y ↦ T(y)` surjects each
  `G`-orbit onto the `t`-subsets of `Fin k`, is `G`-equivariant for the Johnson action, and has
  action kernel `φ.ker` when `1 ≤ t`.
- `thm_altquotient_block_stabilizer`: Theorem `thm:altquotient` (f) — the image under `φ` of the
  setwise stabilizer of the standard block `B = {y ∈ orbit G x | T y = T x}` equals
  `φ.range ⊓ stabilizer (Perm (Fin k)) (T x)`.
-/

public section

open Equiv Equiv.Perm Finset MulAction Pointwise

namespace Papers.arxiv_1512_03547

universe u v

/-! ### Binomial bound `2 ^ k < C(k, k / 4) ^ 2` for `k ≥ 9` -/

private lemma two_pow_lt_sq_choose_quarter {k : ℕ} (hk : 9 ≤ k) :
    2 ^ k < (k.choose (k / 4)) ^ 2 := by
  -- Strong induction with base cases `9, 10, 11, 12` and step `m → m + 4`.
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h13 : n < 13
    · have : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have hm : 9 ≤ n - 4 := by omega
      have hlt : n - 4 < n := by omega
      have hih := ih (n - 4) hlt hm
      set m := n - 4
      have hn : n = m + 4 := by omega
      rw [hn]
      have hq : (m + 4) / 4 = m / 4 + 1 := by omega
      rw [hq, pow_add]
      -- Show `4 * m.choose (m / 4) ≤ (m + 4).choose (m / 4 + 1)`.
      set r := m / 4
      have hr : 2 ≤ r := by omega
      have h4r : 4 * r ≤ m := by omega
      -- Step 1: `(m + 1) * C(m, r) = (r + 1) * C(m + 1, r + 1)`.
      have h1 : (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
        simpa [mul_comm] using Nat.add_one_mul_choose_eq m r
      -- Step 2: `C(m + 1, r + 1) ≤ C(m + 2, r + 1)` etc. Better: use Pascal's identity 3 times:
      -- `(m + 4 - (r + 1)) * C(m + 4, r + 1) = (m + 4) * C(m + 3, r + 1)`, etc.
      -- Actually, `C(m + 4, r + 1) ≥ 2 * C(m + 3, r + 1)` is false, wait:
      -- `(m + 2) * C(m + 1, r + 1) = (m + 1 - r) * C(m + 2, r + 1)`!
      -- Let's use the exact identity: `(a - b) * C(a, b) = a * C(a - 1, b)` for `b ≤ a`!
      have hstep : ∀ a b : ℕ, b ≤ a → (a + 1 - b) * (a + 1).choose b = (a + 1) * a.choose b := by
        intro a b hba
        have hsym1 : (a + 1).choose b = (a + 1).choose (a + 1 - b) :=
          (Nat.choose_symm (by omega)).symm
        have hsym2 : a.choose b = a.choose (a - b) :=
          (Nat.choose_symm hba).symm
        rw [hsym1, hsym2]
        have hsub : a + 1 - b = (a - b) + 1 := by omega
        rw [hsub]
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq a (a - b)).symm
      have h2 := hstep (m + 1) (r + 1) (by omega)
      have h3 := hstep (m + 2) (r + 1) (by omega)
      have h4 := hstep (m + 3) (r + 1) (by omega)
      have hprod :
          (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.choose r))) =
            (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (m + 4).choose (r + 1)))) := by
        have h2' : (m + 1 - r) * (m + 2).choose (r + 1) = (m + 2) * (m + 1).choose (r + 1) := by
          simpa [show m + 1 + 1 - (r + 1) = m + 1 - r by omega] using h2
        have h3' : (m + 2 - r) * (m + 3).choose (r + 1) = (m + 3) * (m + 2).choose (r + 1) := by
          simpa [show m + 2 + 1 - (r + 1) = m + 2 - r by omega] using h3
        have h4' : (m + 3 - r) * (m + 4).choose (r + 1) = (m + 4) * (m + 3).choose (r + 1) := by
          simpa [show m + 3 + 1 - (r + 1) = m + 3 - r by omega] using h4
        calc (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.choose r)))
            = (m + 4) * ((m + 3) * ((m + 2) * ((r + 1) * (m + 1).choose (r + 1)))) := by rw [h1]
          _ = (r + 1) * ((m + 4) * ((m + 3) * ((m + 2) * (m + 1).choose (r + 1)))) := by ring
          _ = (r + 1) * ((m + 4) * ((m + 3) * ((m + 1 - r) * (m + 2).choose (r + 1)))) := by
                rw [← h2']
          _ = (r + 1) * ((m + 1 - r) * ((m + 4) * ((m + 3) * (m + 2).choose (r + 1)))) := by ring
          _ = (r + 1) * ((m + 1 - r) * ((m + 4) * ((m + 2 - r) * (m + 3).choose (r + 1)))) := by
                rw [← h3']
          _ = (r + 1) * ((m + 1 - r) * ((m + 2 - r) * ((m + 4) * (m + 3).choose (r + 1)))) := by
                ring
          _ = (r + 1) *
                ((m + 1 - r) * ((m + 2 - r) * ((m + 3 - r) * (m + 4).choose (r + 1)))) := by
                rw [← h4']
          _ = (m + 3 - r) *
                ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (m + 4).choose (r + 1)))) := by ring
      have hineq :
          (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (4 * (r + 1)))) ≤
            (m + 3) * ((m + 2) * ((m + 1) * (m + 4))) := by
        apply Nat.mul_le_mul (by omega)
        apply Nat.mul_le_mul (by omega)
        apply Nat.mul_le_mul (by omega)
        omega
      have hpos : 0 < (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (r + 1))) := by
        apply Nat.mul_pos (by omega)
        apply Nat.mul_pos (by omega)
        exact Nat.mul_pos (by omega) (by omega)
      have h4le : 4 * m.choose r ≤ (m + 4).choose (r + 1) := by
        by_contra hlt'
        push Not at hlt'
        have h1' :
            (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (m + 4).choose (r + 1)))) <
            (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (4 * m.choose r)))) := by
          have : (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (r + 1))) * (m + 4).choose (r + 1) <
              (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (r + 1))) * (4 * m.choose r) :=
            Nat.mul_lt_mul_of_pos_left hlt' hpos
          linarith
        have h2' : (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (4 * m.choose r)))) ≤
            (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.choose r))) := by
          have := Nat.mul_le_mul_right (m.choose r) hineq
          linarith
        omega
      have hpow4 : 2 ^ 4 = 16 := by decide
      rw [hpow4]
      have hsq : 16 * (m.choose r) ^ 2 ≤ ((m + 4).choose (r + 1)) ^ 2 := by
        nlinarith
      nlinarith

/-! ### Part (a): Unique sandwiching subset `T(x)` -/

/-- **Theorem `thm:altquotient` (a) (Sandwiching subset).** Let `G` act on finite `Ω`,
`φ : G →* Perm (Fin k)` a giant representation with `9 ≤ k` and every `G`-orbit of size `n₀`
satisfying `n₀ ^ 2 ≤ 2 ^ k`. Then for every `x : Ω`, there exists a unique subset
`T : Finset (Fin k)` with `#T < k / 4` (in fact unique among all `U` with `2 * #U < k`) such that
`Alt(k)_(T) ≤ φ(G_x) ≤ Sym(k)_T`. -/
theorem thm_altquotient_sandwich {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    ∃! T : Finset (Fin k), #T < k / 4 ∧
      alternatingGroup (Fin k) ⊓ fixingSubgroup (Perm (Fin k)) (T : Set (Fin k)) ≤
        (stabilizer G x).map φ ∧
      (stabilizer G x).map φ ≤ stabilizer (Perm (Fin k)) T := by
  have hlt_choose : ((stabilizer G x).map φ |>.subgroupOf (alternatingGroup (Fin k))).index <
      (Fintype.card (Fin k)).choose (k / 4) := by
    -- Index of `φ(G_x) ∩ Alt(k)` in `Alt(k)` is at most `|G : G_x| = |orbit G x|`.
    let H := (stabilizer G x).map φ
    -- Map `g ∈ G` to the left coset of `H ∩ Alt(k)` in `Alt(k)`? Easier:
    -- `|(H.subgroupOf Alt(k))| * index = |Alt(k)|`, and `|G : G_x| = |orbit G x|`.
    -- Actually, the subgroup `G₁ = φ⁻¹(Alt(k))` maps surjectively onto `Alt(k)`!
    let G₁ : Subgroup G := (alternatingGroup (Fin k)).comap φ
    let φ₁ : G₁ →* alternatingGroup (Fin k) :=
      { toFun := fun g ↦ ⟨φ g.1, g.2⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun a b ↦ Subtype.ext (map_mul φ a.1 b.1) }
    have hφ₁_surj : Function.Surjective φ₁ := fun y ↦ by
      obtain ⟨g, hg⟩ : (y : Perm (Fin k)) ∈ φ.range := (isGiantRep_iff.mp hgiant) y.2
      exact ⟨⟨g, by change φ g ∈ alternatingGroup (Fin k); rw [hg]; exact y.2⟩, Subtype.ext hg⟩
    -- `(stabilizer G₁ x).map φ₁ ≤ H.subgroupOf (alternatingGroup (Fin k))`.
    have hle_sub : (stabilizer G₁ x).map φ₁ ≤ H.subgroupOf (alternatingGroup (Fin k)) := by
      rintro σ ⟨g, hg, rfl⟩
      exact ⟨g.1, hg, rfl⟩
    -- Surjection `G₁ ⧸ stabilizer G₁ x → alternatingGroup (Fin k) ⧸ H.subgroupOf Alt(k)`.
    have hidx_le : (H.subgroupOf (alternatingGroup (Fin k))).index ≤ (stabilizer G₁ x).index := by
      let f : G₁ ⧸ stabilizer G₁ x →
          alternatingGroup (Fin k) ⧸ H.subgroupOf (alternatingGroup (Fin k)) :=
        Quotient.lift (fun g : G₁ ↦ QuotientGroup.mk (φ₁ g)) fun g₁ g₂ h12 ↦ by
          have hmem : g₁⁻¹ * g₂ ∈ stabilizer G₁ x := QuotientGroup.leftRel_apply.mp h12
          rw [QuotientGroup.eq]
          rw [← map_inv, ← map_mul]
          exact hle_sub ⟨g₁⁻¹ * g₂, hmem, rfl⟩
      have hfsurj : Function.Surjective f := fun q ↦ by
        obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨g, rfl⟩ := hφ₁_surj σ
        exact ⟨QuotientGroup.mk g, rfl⟩
      have : Finite (G₁ ⧸ stabilizer G₁ x) :=
        Finite.of_equiv (orbit G₁ x) (MulAction.orbitEquivQuotientStabilizer G₁ x)
      exact Nat.card_le_card_of_surjective f hfsurj
    have horb1_le : (stabilizer G₁ x).index ≤ Nat.card (orbit G x) := by
      have h1 : (stabilizer G₁ x).index = Nat.card (orbit G₁ x) :=
        (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G₁ x)).symm
      rw [h1]
      exact Nat.card_le_card_of_injective
        (fun y : orbit G₁ x ↦ ⟨y.1, by obtain ⟨g, hg⟩ := y.2; exact ⟨g.1, hg⟩⟩)
        fun y₁ y₂ h ↦ Subtype.ext (congrArg (fun z : orbit G x ↦ z.1) h)
    have hbin := two_pow_lt_sq_choose_quarter hk
    have horbx := horb x
    simp only [Fintype.card_fin]
    change (H.subgroupOf (alternatingGroup (Fin k))).index < k.choose (k / 4)
    have hsq_lt : (H.subgroupOf (alternatingGroup (Fin k))).index ^ 2 < (k.choose (k / 4)) ^ 2 := by
      have hle_orb : (H.subgroupOf (alternatingGroup (Fin k))).index ≤ Nat.card (orbit G x) :=
        hidx_le.trans horb1_le
      have hsq_le : (H.subgroupOf (alternatingGroup (Fin k))).index ^ 2 ≤
          (Nat.card (orbit G x)) ^ 2 := Nat.pow_le_pow_left hle_orb 2
      omega
    nlinarith
  obtain ⟨T, hTlt, hTfix, hTstab⟩ := hJL (n := k) (t := k / 4) hk (by omega) (by omega)
    ((stabilizer G x).map φ) (by simpa [Fintype.card_fin] using hlt_choose)
  refine ⟨T, ⟨hTlt, hTfix, hTstab⟩, fun U ⟨hUlt, hUfix, hUstab⟩ ↦ ?_⟩
  have h1 : U ⊆ T := obs_unique (by simp; omega) (by simp; omega) (by simp; omega)
    (hTfix.trans hUstab)
  have h2 : T ⊆ U := obs_unique (by simp; omega) (by simp; omega) (by simp; omega)
    (hUfix.trans hTstab)
  exact Finset.Subset.antisymm h1 h2

/-- The canonical unique sandwiching subset `T(x) ⊆ Fin k` from Theorem `thm:altquotient` (a). -/
noncomputable def standardSubset {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) : Finset (Fin k) :=
  Classical.choose (thm_altquotient_sandwich hJL hk horb φ hgiant x)

/-- Specification of `standardSubset`: `#(T x) < k / 4` and
`Alt(k)_(T x) ≤ φ(G_x) ≤ Sym(k)_{T x}`. -/
theorem standardSubset_spec {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    #(standardSubset hJL hk horb φ hgiant x) < k / 4 ∧
      alternatingGroup (Fin k) ⊓
          fixingSubgroup (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x : Set (Fin k)) ≤
        (stabilizer G x).map φ ∧
      (stabilizer G x).map φ ≤ stabilizer (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x) :=
  (Classical.choose_spec (thm_altquotient_sandwich hJL hk horb φ hgiant x)).1

/-- Uniqueness of `standardSubset` among all subsets `U` with `2 * #U < k`. -/
theorem standardSubset_unique {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) {U : Finset (Fin k)}
    (hUlt : 2 * #U < k)
    (hUfix : alternatingGroup (Fin k) ⊓ fixingSubgroup (Perm (Fin k)) (U : Set (Fin k)) ≤
      (stabilizer G x).map φ)
    (hUstab : (stabilizer G x).map φ ≤ stabilizer (Perm (Fin k)) U) :
    U = standardSubset hJL hk horb φ hgiant x := by
  obtain ⟨hTlt, hTfix, hTstab⟩ := standardSubset_spec hJL hk horb φ hgiant x
  have h1 : U ⊆ standardSubset hJL hk horb φ hgiant x :=
    obs_unique (by simp; omega) (by simp; omega) (by simp; omega) (hTfix.trans hUstab)
  have h2 : standardSubset hJL hk horb φ hgiant x ⊆ U :=
    obs_unique (by simp; omega) (by simp; omega) (by simp; omega) (hUfix.trans hTstab)
  exact Finset.Subset.antisymm h1 h2

/-- **Equation `eq:conjugates` (`G`-equivariance of `T(x)`).**
For every `g : G` and `x : Ω`, `T(g • x) = (T(x)).image (φ g)`. -/
theorem standardSubset_smul {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (g : G) (x : Ω) :
    standardSubset hJL hk horb φ hgiant (g • x) =
      (standardSubset hJL hk horb φ hgiant x).image (φ g) := by
  symm
  refine standardSubset_unique hJL hk horb φ hgiant (g • x) ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ (φ g).injective]
    have hlt := (standardSubset_spec hJL hk horb φ hgiant x).1
    omega
  · intro σ ⟨hσalt, hσfix⟩
    have hconj_alt : (φ g)⁻¹ * σ * φ g ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, mem_alternatingGroup.mp hσalt]
      simp
    have hconj_fix : (φ g)⁻¹ * σ * φ g ∈
        fixingSubgroup (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x : Set (Fin k)) := by
      have hσfix' : σ ∈ fixingSubgroup (Perm (Fin k))
          ((standardSubset hJL hk horb φ hgiant x).image (φ g) : Set (Fin k)) := hσfix
      rw [mem_fixingSubgroup_iff] at hσfix' ⊢
      intro i hi
      have hgi : φ g i ∈ ((standardSubset hJL hk horb φ hgiant x).image (φ g) : Set (Fin k)) := by
        simp only [Finset.mem_coe, Finset.mem_image]
        exact ⟨i, hi, rfl⟩
      have hfix := hσfix' (φ g i) hgi
      change ((φ g)⁻¹ * σ * φ g) i = i
      simp only [Perm.mul_apply]
      rw [show σ (φ g i) = φ g i from hfix]
      simp
    obtain ⟨h, hh, hφh⟩ :=
      (standardSubset_spec hJL hk horb φ hgiant x).2.1 ⟨hconj_alt, hconj_fix⟩
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · change (g * h * g⁻¹) • (g • x) = g • x
      have hh' : h • x = x := hh
      calc (g * h * g⁻¹) • (g • x) = g • (h • (g⁻¹ • (g • x))) := by simp [mul_smul]
        _ = g • (h • x) := by rw [inv_smul_smul]
        _ = g • x := by rw [hh']
    · rw [map_mul, map_mul, map_inv, hφh]
      group
  · rintro σ ⟨h, hh, rfl⟩
    have hconj_mem : g⁻¹ * h * g ∈ stabilizer G x := by
      change (g⁻¹ * h * g) • x = x
      have hh' : h • (g • x) = g • x := hh
      calc (g⁻¹ * h * g) • x = g⁻¹ • (h • (g • x)) := by simp [mul_smul]
        _ = g⁻¹ • (g • x) := by rw [hh']
        _ = x := inv_smul_smul g x
    have hstab_x : φ (g⁻¹ * h * g) ∈
        stabilizer (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x) :=
      (standardSubset_spec hJL hk horb φ hgiant x).2.2 ⟨g⁻¹ * h * g, hconj_mem, rfl⟩
    rw [mem_stabilizer_iff] at hstab_x ⊢
    change ((standardSubset hJL hk horb φ hgiant x).image (φ g)).image (φ h) =
      (standardSubset hJL hk horb φ hgiant x).image (φ g)
    rw [Finset.image_image]
    have hcomp : (φ h ∘ φ g : Fin k → Fin k) = φ g ∘ φ (g⁻¹ * h * g) := by
      ext i
      simp [map_mul, map_inv]
    rw [hcomp, ← Finset.image_image]
    have hstab_img : (standardSubset hJL hk horb φ hgiant x).image (φ (g⁻¹ * h * g)) =
        standardSubset hJL hk horb φ hgiant x := hstab_x
    rw [hstab_img]

/-! ### Parts (b), (c), (d): Affectedness, Orbit Cardinality, and Unaffected Stabilizer -/

/-- **Theorem `thm:altquotient` (b).** `x ∈ Ω` is affected by `φ` iff `1 ≤ #(T x)`. -/
theorem thm_altquotient_affected_iff {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    IsAffected φ x ↔ 1 ≤ #(standardSubset hJL hk horb φ hgiant x) := by
  obtain ⟨hTlt, hTfix, hTstab⟩ := standardSubset_spec hJL hk horb φ hgiant x
  rw [isAffected_iff]
  constructor
  · intro haff
    by_contra h0
    have hemp : standardSubset hJL hk horb φ hgiant x = ∅ := Finset.card_eq_zero.mp (by omega)
    apply haff
    intro σ hσ
    apply hTfix
    refine ⟨hσ, ?_⟩
    rw [hemp, Finset.coe_empty]
    exact (mem_fixingSubgroup_iff (Perm (Fin k))).mpr fun _ h ↦ absurd h (Set.notMem_empty _)
  · intro hpos hle
    -- `Alt(k) ≤ φ(G_x) ≤ Sym(k)_{T x}` with `1 ≤ #T < k / 4` contradicts transitivity of `Alt(k)`.
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #(standardSubset hJL hk horb φ hgiant x))
    have hcomp_pos : 2 ≤ #(standardSubset hJL hk horb φ hgiant x)ᶜ := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨b, hb, c, hc, hbc⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < #(standardSubset hJL hk horb φ hgiant x)ᶜ)
    rw [Finset.mem_compl] at hb hc
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
    let σ : Perm (Fin k) := Equiv.swap a b * Equiv.swap b c
    have hσalt : σ ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hbc]
      decide
    have hσstab : σ ∈ stabilizer (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x) :=
      hTstab (hle hσalt)
    rw [mem_stabilizer_iff] at hσstab
    have hσa : σ a ∈ standardSubset hJL hk horb φ hgiant x := by
      have : σ a ∈ (standardSubset hJL hk horb φ hgiant x).image σ :=
        Finset.mem_image_of_mem σ ha
      exact hσstab ▸ this
    have hval : σ a = b := by
      simp [σ, Perm.mul_apply, Equiv.swap_apply_def, hab, hac]
    exact hb (hval ▸ hσa)

/-- **Theorem `thm:altquotient` (c).** For every `y` in the `G`-orbit of `x`, `#(T y) = #(T x)`. -/
theorem thm_altquotient_orbit_card {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) {x y : Ω} (hy : y ∈ orbit G x) :
    #(standardSubset hJL hk horb φ hgiant y) = #(standardSubset hJL hk horb φ hgiant x) := by
  obtain ⟨g, rfl⟩ := hy
  rw [standardSubset_smul hJL hk horb φ hgiant g x,
    Finset.card_image_of_injective _ (φ g).injective]

/-- **Theorem `thm:altquotient` (d).** The pointwise stabilizer of the unaffected set still maps
onto `Alt(k)`. -/
theorem thm_altquotient_unaffected {G : Type u} {Ω : Type v} [Group G] [Finite G] [MulAction G Ω]
    [Finite Ω]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    {k : ℕ} (hk : 9 ≤ k)
    (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) :
    alternatingGroup (Fin k) ≤ (fixingSubgroup G {x : Ω | ¬ IsAffected φ x}).map φ := by
  refine thm_unaffected hOS hSchreier hGL hk (fun x ↦ ?_) φ hgiant
  have h1 : k < 2 * (k - 2) := by omega
  have h2 : 2 ^ k < 2 ^ (2 * (k - 2)) := Nat.pow_lt_pow_right (by decide) h1
  have h3 : (Nat.card (orbit G x)) ^ 2 < (2 ^ (k - 2)) ^ 2 := by
    calc (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k := horb x
      _ < 2 ^ (2 * (k - 2)) := h2
      _ = (2 ^ (k - 2)) ^ 2 := by rw [mul_comm, pow_mul]
  by_contra hle
  push Not at hle
  have hsq : (2 ^ (k - 2)) ^ 2 ≤ (Nat.card (orbit G x)) ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- **Theorem `thm:altquotient` (d) (Existence of an affected orbit).** When `G` acts faithfully
on `Ω`, at least one element of `Ω` is affected by `φ`. -/
theorem thm_altquotient_exists_affected {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω]
    (hOS : ONanScottHyp.{u, u}) (hSchreier : SchreierHyp.{u}) (hGL : AltInvolvementGLHyp)
    {k : ℕ} (hk : 9 ≤ k)
    (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) :
    ∃ x : Ω, IsAffected φ x := by
  by_contra hnone
  push Not at hnone
  have huna := thm_altquotient_unaffected hOS hSchreier hGL hk horb φ hgiant
  have hfix : fixingSubgroup G {x : Ω | ¬ IsAffected φ x} = ⊥ := by
    ext g
    simp only [mem_fixingSubgroup_iff, Set.mem_ofPred_eq, Subgroup.mem_bot]
    exact ⟨fun h ↦ FaithfulSMul.eq_of_smul_eq_smul fun x ↦ by rw [one_smul]; exact h x (hnone x),
      fun h x _ ↦ by simp [h]⟩
  rw [hfix, Subgroup.map_bot] at huna
  let σ : Perm (Fin k) :=
    Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hσ_alt : σ ∈ alternatingGroup (Fin k) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by intro h; simp [Fin.ext_iff] at h),
      Equiv.Perm.sign_swap (by intro h; simp [Fin.ext_iff] at h)]
    decide
  have hσ_one : σ = 1 := Subgroup.mem_bot.mp (huna hσ_alt)
  have h0 : (σ ⟨0, by omega⟩).val = ((1 : Perm (Fin k)) ⟨0, by omega⟩).val :=
    congrArg (fun τ : Perm (Fin k) ↦ (τ ⟨0, by omega⟩).val) hσ_one
  simp [σ, Equiv.swap_apply_def] at h0

/-! ### Parts (e) and (f): Johnson Action on Standard Blocks and Block Stabilizers -/

/-- `Alt(k)` acts transitively on `t`-subsets of `Fin k` whenever `t + 2 ≤ k`. -/
private lemma alternating_transitive_powersetCard {k t : ℕ} (ht : t + 2 ≤ k)
    (S₁ S₂ : Finset (Fin k)) (hS₁ : #S₁ = t) (hS₂ : #S₂ = t) :
    ∃ σ ∈ alternatingGroup (Fin k), S₁.image σ = S₂ := by
  -- First pick any `τ : Perm (Fin k)` sending `S₁` to `S₂`.
  have hcompl : #S₁ᶜ = #S₂ᶜ := by rw [Finset.card_compl, Finset.card_compl, hS₁, hS₂]
  have eS : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simp [hS₁, hS₂])
  have eC : (S₁ᶜ : Finset (Fin k)) ≃ (S₂ᶜ : Finset (Fin k)) :=
    Fintype.equivOfCardEq (by simp [hS₁, hS₂])
  classical
  let τ : Perm (Fin k) :=
    { toFun := fun i ↦ if h : i ∈ S₁ then (eS ⟨i, h⟩).1 else (eC ⟨i, Finset.mem_compl.mpr h⟩).1
      invFun := fun j ↦
        if h : j ∈ S₂ then (eS.symm ⟨j, h⟩).1 else (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).1
      left_inv := fun i ↦ by
        by_cases h : i ∈ S₁
        · have h2 : (eS ⟨i, h⟩).1 ∈ S₂ := (eS ⟨i, h⟩).2
          simp [h, h2]
        · have h2 : (eC ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ S₂ :=
            Finset.mem_compl.mp (eC ⟨i, Finset.mem_compl.mpr h⟩).2
          simp [h, h2]
      right_inv := fun j ↦ by
        by_cases h : j ∈ S₂
        · have h1 : (eS.symm ⟨j, h⟩).1 ∈ S₁ := (eS.symm ⟨j, h⟩).2
          simp [h, h1]
        · have h1 : (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ S₁ :=
            Finset.mem_compl.mp (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).2
          simp [h, h1] }
  have hτimg : S₁.image τ = S₂ := by
    ext j
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp [τ, hi, (eS ⟨i, hi⟩).2]
    · intro hj
      refine ⟨(eS.symm ⟨j, hj⟩).1, (eS.symm ⟨j, hj⟩).2, ?_⟩
      simp [τ, (eS.symm ⟨j, hj⟩).2]
  by_cases hsign : Perm.sign τ = 1
  · exact ⟨τ, mem_alternatingGroup.mpr hsign, hτimg⟩
  · -- Multiply by a transposition inside `S₂ᶜ` (which has size `k - t ≥ 2`).
    have hc2 : 2 ≤ #S₂ᶜ := by rw [Finset.card_compl, Fintype.card_fin, hS₂]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #S₂ᶜ)
    rw [Finset.mem_compl] at hu hv
    refine ⟨Equiv.swap u v * τ, ?_, ?_⟩
    · rw [mem_alternatingGroup, map_mul, sign_swap huv]
      rcases Int.units_eq_one_or (Perm.sign τ) with h1 | hm1
      · exact absurd h1 hsign
      · rw [hm1]; decide
    · rw [← hτimg]
      ext j
      simp only [Finset.mem_image, Perm.mul_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hτi : τ i ∈ S₂ := hτimg ▸ Finset.mem_image_of_mem τ hi
        have hne1 : τ i ≠ u := fun h ↦ hu (h ▸ hτi)
        have hne2 : τ i ≠ v := fun h ↦ hv (h ▸ hτi)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hτi : τ i ∈ S₂ := hτimg ▸ Finset.mem_image_of_mem τ hi
        have hne1 : τ i ≠ u := fun h ↦ hu (h ▸ hτi)
        have hne2 : τ i ≠ v := fun h ↦ hv (h ▸ hτi)
        exact ⟨i, hi, by rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]⟩

/-- **Theorem `thm:altquotient` (e) (Johnson group action on standard blocks).**
For every orbit `Δ = orbit G x` with `t = #(T x)`:
1. The map `y ↦ T y` maps `Δ` surjectively onto `(univ : Finset (Fin k)).powersetCard t` (of
   cardinality `k.choose t`), intertwining the `G`-action with `S ↦ S.image (φ g)`.
2. If `1 ≤ t`, then the kernel of the `G`-action on the standard blocks in `Δ` equals `φ.ker`. -/
theorem thm_altquotient_johnson {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    (∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard #(standardSubset hJL hk horb φ hgiant x),
        ∃ y ∈ orbit G x, standardSubset hJL hk horb φ hgiant y = S) ∧
    (1 ≤ #(standardSubset hJL hk horb φ hgiant x) →
      ∀ g : G, (∀ y ∈ orbit G x,
        standardSubset hJL hk horb φ hgiant (g • y) = standardSubset hJL hk horb φ hgiant y) ↔
          g ∈ φ.ker) := by
  set T₀ := standardSubset hJL hk horb φ hgiant x
  have hT₀lt : #T₀ < k / 4 := (standardSubset_spec hJL hk horb φ hgiant x).1
  refine ⟨fun S hS ↦ ?_, fun htpos g ↦ ?_⟩
  · rw [Finset.mem_powersetCard] at hS
    obtain ⟨σ, hσalt, hσimg⟩ := alternating_transitive_powersetCard (by omega) T₀ S rfl hS.2
    obtain ⟨g, hφg⟩ := (isGiantRep_iff.mp hgiant) hσalt
    refine ⟨g • x, mem_orbit x g, ?_⟩
    rw [standardSubset_smul hJL hk horb φ hgiant g x, hφg, hσimg]
  · constructor
    · intro hfix
      -- `φ g` fixes every `#T₀`-subset of `Fin k`, so `φ g = 1` (since `1 ≤ #T₀ < k / 4 < k`).
      change φ g = 1
      ext i
      by_contra hne
      -- Pick a `#T₀`-subset `S` containing `i` and not containing `φ g i`.
      have hcard_rest : #T₀ - 1 ≤ #(({i, φ g i} : Finset (Fin k))ᶜ) := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hle2 : #({i, φ g i} : Finset (Fin k)) ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcard_rest
      have hiR : i ∉ R := fun h ↦ by
        have := hRsub h; simp at this
      have hgiR : φ g i ∉ R := fun h ↦ by
        have := hRsub h; simp at this
      let S : Finset (Fin k) := insert i R
      have hScard : #S = #T₀ := by
        rw [Finset.card_insert_of_notMem hiR, hRcard]; omega
      have hSmem : S ∈ (Finset.univ : Finset (Fin k)).powersetCard #T₀ :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
      obtain ⟨σ, hσalt, hσimg⟩ := alternating_transitive_powersetCard (by omega) T₀ S rfl hScard
      obtain ⟨h, hφh⟩ := (isGiantRep_iff.mp hgiant) hσalt
      have hy : h • x ∈ orbit G x := mem_orbit x h
      have hTy : standardSubset hJL hk horb φ hgiant (h • x) = S := by
        rw [standardSubset_smul hJL hk horb φ hgiant h x, hφh, hσimg]
      have hSfix : S.image (φ g) = S := by
        have := hfix (h • x) hy
        rw [standardSubset_smul hJL hk horb φ hgiant g (h • x), hTy] at this
        exact this
      have hgiS : φ g i ∈ S := hSfix ▸ Finset.mem_image_of_mem (φ g) (Finset.mem_insert_self i R)
      rcases Finset.mem_insert.mp hgiS with heq | hmemR
      · exact hne (congrArg Fin.val heq)
      · exact hgiR hmemR
    · intro hker y _
      rw [standardSubset_smul hJL hk horb φ hgiant g y, show φ g = 1 from hker]
      simp

/-- **Theorem `thm:altquotient` (f) (Standard block stabilizer).**
For the standard block `B = {y ∈ orbit G x | T y = T x}`, the image under `φ` of the setwise
stabilizer of `B` equals `φ.range ⊓ stabilizer (Perm (Fin k)) (T x)`. -/
theorem thm_altquotient_block_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, (Nat.card (orbit G x)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    (stabilizer G ({y : Ω | y ∈ orbit G x ∧
        standardSubset hJL hk horb φ hgiant y =
          standardSubset hJL hk horb φ hgiant x} : Set Ω)).map φ =
      φ.range ⊓ stabilizer (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x) := by
  set T₀ := standardSubset hJL hk horb φ hgiant x
  set B : Set Ω := {y : Ω | y ∈ orbit G x ∧ standardSubset hJL hk horb φ hgiant y = T₀}
  ext σ
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    have hxB : x ∈ B := ⟨mem_orbit_self x, rfl⟩
    have hgxB : g • x ∈ B := by
      have hmem : g • x ∈ g • B := Set.smul_mem_smul_set hxB
      rwa [mem_stabilizer_iff.mp hg] at hmem
    rw [mem_stabilizer_iff]
    change T₀.image (φ g) = T₀
    rw [← standardSubset_smul hJL hk horb φ hgiant g x]
    exact hgxB.2
  · rintro ⟨⟨g, rfl⟩, hstab⟩
    refine ⟨g, ?_, rfl⟩
    rw [mem_stabilizer_iff]
    ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem]
    have himg : T₀.image (φ g) = T₀ := hstab
    have hinv_img : T₀.image (φ g⁻¹) = T₀ := by
      rw [map_inv]
      ext i
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : j ∈ T₀.image (φ g) := himg.symm ▸ hj
        obtain ⟨l, hl, hlj⟩ := Finset.mem_image.mp hj'
        simpa [← hlj] using hl
      · intro hi
        exact ⟨φ g i, himg ▸ Finset.mem_image_of_mem (φ g) hi, by simp⟩
    constructor
    · rintro ⟨hyorb, hyT⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨h, hh⟩ := hyorb
        dsimp at hh
        exact ⟨g * h, by dsimp; rw [mul_smul, hh, smul_inv_smul]⟩
      · have := standardSubset_smul hJL hk horb φ hgiant g (g⁻¹ • y)
        rw [smul_inv_smul, hyT, himg] at this
        exact this
    · rintro ⟨hyorb, hyT⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨h, hh⟩ := hyorb
        dsimp at hh
        exact ⟨g⁻¹ * h, by dsimp; rw [mul_smul, hh]⟩
      · rw [standardSubset_smul hJL hk horb φ hgiant g⁻¹ y, hyT, hinv_img]

/-! ### Part (g): Other Systems of Imprimitivity (`item:othersystems`) -/

/-- **Theorem `thm:altquotient` (g) (Other systems of imprimitivity, `item:othersystems`).**
Let `C ⊆ orbit G x` be a block of a system of imprimitivity `Ψ = orbit G C` on `orbit G x`
with `x ∈ C`, such that the kernel of `G`'s action on `Ψ` equals `φ.ker`. Then there exists a
unique nonempty subset `T_C ⊆ T(x)` (with `#T_C < k / 4`) sandwiching `φ(G_C)`. Moreover, if
`G` acts primitively on `Ψ` (equivalently `IsCoatom (stabilizer G C)`), then
`φ(G_C) = φ.range ⊓ Sym(k)_{T_C}`, `|Ψ| = k.choose #T_C`, and `C` equals the standard block of `x`
if and only if `T_C = T(x)` (so any other primitive system with kernel `φ.ker` has `T_C ⊂ T(x)`
strictly). -/
theorem thm_altquotient_other_systems {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hJL : JordanLiebeckHyp)
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ y : Ω, (Nat.card (orbit G y)) ^ 2 ≤ 2 ^ k)
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) {x : Ω} {C : Set Ω}
    (hxC : x ∈ C) (hCsub : C ⊆ orbit G x)
    (hblock : ∀ g : G, (g • C ∩ C).Nonempty → g • C = C)
    (hker : fixingSubgroup G (orbit G C) = φ.ker) :
    ∃! T_C : Finset (Fin k), #T_C < k / 4 ∧ T_C.Nonempty ∧
      T_C ⊆ standardSubset hJL hk horb φ hgiant x ∧
      alternatingGroup (Fin k) ⊓ fixingSubgroup (Perm (Fin k)) (T_C : Set (Fin k)) ≤
        (stabilizer G C).map φ ∧
      (stabilizer G C).map φ ≤ stabilizer (Perm (Fin k)) T_C ∧
      (IsCoatom (stabilizer G C) →
        (stabilizer G C).map φ = φ.range ⊓ stabilizer (Perm (Fin k)) T_C ∧
        Nat.card (orbit G C) = k.choose #T_C ∧
        (C = {y : Ω | y ∈ orbit G x ∧
          standardSubset hJL hk horb φ hgiant y = standardSubset hJL hk horb φ hgiant x} ↔
          T_C = standardSubset hJL hk horb φ hgiant x)) := by
  have hGx_le_GC : stabilizer G x ≤ stabilizer G C := by
    intro g hg
    exact hblock g ⟨x, Set.mem_inter
      (by rw [← mem_stabilizer_iff.mp hg]; exact Set.smul_mem_smul_set hxC) hxC⟩
  have hker_le_GC : φ.ker ≤ stabilizer G C := by
    intro g hg
    have hfix : g ∈ fixingSubgroup G (orbit G C) := hker.symm ▸ hg
    exact hfix ⟨C, mem_orbit_self C⟩
  have hcard_le : Nat.card (orbit G C) ≤ Nat.card (orbit G x) := by
    let f : orbit G x → orbit G C := fun y ↦
      ⟨(Classical.choose y.2) • C, mem_orbit C (Classical.choose y.2)⟩
    have hfsurj : Function.Surjective f := by
      rintro ⟨D, g, rfl⟩
      refine ⟨⟨g • x, mem_orbit x g⟩, Subtype.ext ?_⟩
      change (Classical.choose (mem_orbit x g)) • C = g • C
      set h := Classical.choose (mem_orbit x g)
      have hh : h • x = g • x := Classical.choose_spec (mem_orbit x g)
      have hinv : g⁻¹ * h ∈ stabilizer G x := by
        rw [mem_stabilizer_iff, mul_smul, hh, inv_smul_smul]
      have hinvC : (g⁻¹ * h) • C = C := hGx_le_GC hinv
      rw [mul_smul] at hinvC
      calc h • C = g • (g⁻¹ • (h • C)) := by rw [smul_inv_smul]
        _ = g • C := by rw [hinvC]
    exact Nat.card_le_card_of_surjective f hfsurj
  have horbC : ∀ D : orbit G C, (Nat.card (orbit G D)) ^ 2 ≤ 2 ^ k := by
    rintro ⟨D, g₀, rfl⟩
    have hcardD : Nat.card (orbit G (⟨g₀ • C, mem_orbit C g₀⟩ : orbit G C)) =
        Nat.card (orbit G C) := by
      have hbij : Function.Bijective
          (fun z : orbit G (⟨g₀ • C, mem_orbit C g₀⟩ : orbit G C) ↦
            (z.1 : orbit G C)) := by
        refine ⟨fun a b h ↦ Subtype.ext h, ?_⟩
        rintro ⟨E, g, rfl⟩
        refine ⟨⟨⟨g • C, mem_orbit C g⟩, g * g₀⁻¹, Subtype.ext ?_⟩, rfl⟩
        change (g * g₀⁻¹) • (g₀ • C) = g • C
        rw [mul_smul, inv_smul_smul]
      exact Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [hcardD]
    exact (Nat.pow_le_pow_left hcard_le 2).trans (horb x)
  let C₀ : orbit G C := ⟨C, mem_orbit_self C⟩
  have hstab_eq : stabilizer G C₀ = stabilizer G C := by
    ext g
    simp [C₀, mem_stabilizer_iff, Subtype.ext_iff]
  obtain ⟨T_C, ⟨hTC_lt, hTC_fix, hTC_stab⟩, hTC_uniq⟩ :=
    thm_altquotient_sandwich hJL hk horbC φ hgiant C₀
  rw [hstab_eq] at hTC_fix hTC_stab
  have hTC_sub : T_C ⊆ standardSubset hJL hk horb φ hgiant x := by
    have hTx := standardSubset_spec hJL hk horb φ hgiant x
    exact obs_unique (by simp; omega) (by simp; omega) (by simp; omega)
      (hTx.2.1.trans ((Subgroup.map_mono hGx_le_GC).trans hTC_stab))
  have hTC_nonempty : T_C.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have halt_le : alternatingGroup (Fin k) ≤ (stabilizer G C).map φ := by
      intro σ hσ
      exact hTC_fix ⟨hσ, by simp [hemp]⟩
    have hcomap_le : (alternatingGroup (Fin k)).comap φ ≤ fixingSubgroup G (orbit G C) := by
      intro g hg D
      obtain ⟨h, hh⟩ := D.2
      rw [← hh]
      have hconj : h⁻¹ * g * h ∈ (alternatingGroup (Fin k)).comap φ := by
        change φ (h⁻¹ * g * h) ∈ alternatingGroup (Fin k)
        rw [map_mul, map_mul, map_inv]
        simpa [inv_inv] using alternatingGroup.normal.conj_mem (φ g) hg (φ h)⁻¹
      obtain ⟨g', hg', hφg'⟩ := halt_le hconj
      have hdiff : g'⁻¹ * (h⁻¹ * g * h) ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hφg', inv_mul_cancel]
      have hmemC : h⁻¹ * g * h ∈ stabilizer G C := by
        have := Subgroup.mul_mem _ hg' (hker_le_GC hdiff)
        simpa [mul_assoc] using this
      have hsmul : (h⁻¹ * g * h) • C = C := hmemC
      rw [mul_smul, mul_smul] at hsmul
      calc g • (h • C) = h • (h⁻¹ • (g • (h • C))) := by rw [smul_inv_smul]
        _ = h • C := by rw [hsmul]
    rw [hker] at hcomap_le
    let σ : Perm (Fin k) :=
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    have hσ_alt : σ ∈ alternatingGroup (Fin k) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by intro h; simp [Fin.ext_iff] at h),
        Equiv.Perm.sign_swap (by intro h; simp [Fin.ext_iff] at h)]
      decide
    obtain ⟨g, hg⟩ := (isGiantRep_iff.mp hgiant) hσ_alt
    have hgker : φ g = 1 := MonoidHom.mem_ker.mp (hcomap_le (show φ g ∈ alternatingGroup (Fin k)
      by rw [hg]; exact hσ_alt))
    rw [hg] at hgker
    have h0 : (σ ⟨0, by omega⟩).val = ((1 : Perm (Fin k)) ⟨0, by omega⟩).val :=
      congrArg (fun τ : Perm (Fin k) ↦ (τ ⟨0, by omega⟩).val) hgker
    simp [σ, Equiv.swap_apply_def] at h0
  refine ⟨T_C, ⟨hTC_lt, hTC_nonempty, hTC_sub, hTC_fix, hTC_stab, ?_⟩, ?_⟩
  · intro hcoat
    set H_T : Subgroup G := (stabilizer (Perm (Fin k)) T_C).comap φ
    have hGC_le_HT : stabilizer G C ≤ H_T := fun g hg ↦ hTC_stab ⟨g, hg, rfl⟩
    have hHT_ne_top : H_T ≠ ⊤ := by
      intro htop
      obtain ⟨i, hi⟩ := hTC_nonempty
      have hexj : ∃ j : Fin k, j ∉ T_C := by
        by_contra hall; push Not at hall
        have : #T_C = k := by
          have : T_C = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          simp [this]
        omega
      obtain ⟨j, hj⟩ := hexj
      have hexm : ∃ m : Fin k, m ∉ T_C ∧ m ≠ j := by
        by_contra hall; push Not at hall
        have : T_C ∪ {j} = Finset.univ := by
          ext m; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
          by_contra hm; push Not at hm; exact hm.2 (hall m hm.1)
        have hle : k ≤ #T_C + 1 := by
          calc k = #(Finset.univ : Finset (Fin k)) := by simp
            _ = #(T_C ∪ {j}) := by rw [this]
            _ ≤ #T_C + #{j} := Finset.card_union_le _ _
            _ = #T_C + 1 := by simp
        omega
      obtain ⟨m, hm, hmj⟩ := hexm
      let σ : Perm (Fin k) := Equiv.swap i j * Equiv.swap j m
      have hσ_alt : σ ∈ alternatingGroup (Fin k) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul,
          Equiv.Perm.sign_swap (show i ≠ j from fun h ↦ hj (h ▸ hi)),
          Equiv.Perm.sign_swap hmj.symm]
        decide
      obtain ⟨g, hg⟩ := (isGiantRep_iff.mp hgiant) hσ_alt
      have hgHT : g ∈ H_T := htop ▸ Subgroup.mem_top g
      have hstabσ : σ ∈ stabilizer (Perm (Fin k)) T_C := hg ▸ hgHT
      have himg : T_C.image σ = T_C := hstabσ
      have hσi : σ i ∈ T_C := himg ▸ Finset.mem_image_of_mem σ hi
      have hσi_eq : σ i = j := by
        simp only [σ, Perm.mul_apply, Equiv.swap_apply_def]
        have him : i ≠ m := fun h ↦ hm (h ▸ hi)
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [him, hij]
      exact hj (hσi_eq ▸ hσi)
    have hGC_eq_HT : stabilizer G C = H_T := by
      by_contra hne
      exact hHT_ne_top (hcoat.2 H_T (lt_of_le_of_ne hGC_le_HT hne))
    have hmap_eq : (stabilizer G C).map φ = φ.range ⊓ stabilizer (Perm (Fin k)) T_C := by
      rw [hGC_eq_HT]
      ext σ
      simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range, Subgroup.mem_comap, H_T]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, rfl⟩, hg⟩
      · rintro ⟨⟨g, rfl⟩, hg⟩; exact ⟨g, hg, rfl⟩
    have hcard_eq : Nat.card (orbit G C) = k.choose #T_C := by
      let ψ : orbit G C → {U : Finset (Fin k) // #U = #T_C} := fun D ↦
        ⟨T_C.image (φ (Classical.choose D.2)),
          Finset.card_image_of_injective _ (φ (Classical.choose D.2)).injective⟩
      have hψ_inj : Function.Injective ψ := by
        rintro ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ h
        have h1 : (Classical.choose hD₁) • C = D₁ := Classical.choose_spec hD₁
        have h2 : (Classical.choose hD₂) • C = D₂ := Classical.choose_spec hD₂
        have himg : T_C.image (φ (Classical.choose hD₁)) = T_C.image (φ (Classical.choose hD₂)) :=
          congrArg Subtype.val h
        have hmemHT : (Classical.choose hD₂)⁻¹ * Classical.choose hD₁ ∈ H_T := by
          change T_C.image (φ ((Classical.choose hD₂)⁻¹ * Classical.choose hD₁)) = T_C
          rw [map_mul, map_inv]
          set τ₁ : Perm (Fin k) := φ (Classical.choose hD₁)
          set τ₂ : Perm (Fin k) := φ (Classical.choose hD₂)
          have hcomp : T_C.image (⇑(τ₂⁻¹ * τ₁)) = (T_C.image τ₁).image (⇑τ₂⁻¹) := by
            rw [Finset.image_image]; rfl
          rw [hcomp, himg, Finset.image_image]
          ext a; simp
        have hmemGC : (Classical.choose hD₂)⁻¹ * Classical.choose hD₁ ∈ stabilizer G C :=
          hGC_eq_HT ▸ hmemHT
        have hsmul : ((Classical.choose hD₂)⁻¹ * Classical.choose hD₁) • C = C := hmemGC
        rw [mul_smul, h1] at hsmul
        apply Subtype.ext
        calc D₁ = (Classical.choose hD₂) • ((Classical.choose hD₂)⁻¹ • D₁) := by
                rw [smul_inv_smul]
          _ = (Classical.choose hD₂) • C := by rw [hsmul]
          _ = D₂ := h2
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨U, hU⟩
        obtain ⟨σ, hσalt, hσimg⟩ :=
          alternating_transitive_powersetCard (by omega) T_C U rfl hU
        obtain ⟨g, hg⟩ := (isGiantRep_iff.mp hgiant) hσalt
        refine ⟨⟨g • C, mem_orbit C g⟩, Subtype.ext ?_⟩
        set h := Classical.choose (mem_orbit C g)
        have hh : h • C = g • C := Classical.choose_spec (mem_orbit C g)
        have hdiff : g⁻¹ * h ∈ stabilizer G C := by
          rw [mem_stabilizer_iff, mul_smul, hh, inv_smul_smul]
        have hstab_diff : T_C.image (φ (g⁻¹ * h)) = T_C := by
          have : g⁻¹ * h ∈ H_T := hGC_eq_HT ▸ hdiff
          exact this
        change T_C.image (φ h) = U
        calc T_C.image (φ h) = T_C.image (φ g * φ (g⁻¹ * h)) := by
              rw [← map_mul, mul_inv_cancel_left]
          _ = (T_C.image (φ (g⁻¹ * h))).image (φ g) := by rw [Finset.image_image]; rfl
          _ = T_C.image (φ g) := by rw [hstab_diff]
          _ = T_C.image σ := by rw [hg]
          _ = U := hσimg
      rw [Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)]
      have hcard_pow : Nat.card {U : Finset (Fin k) // #U = #T_C} =
          #(Finset.powersetCard #T_C (Finset.univ : Finset (Fin k))) := by
        rw [Nat.card_eq_fintype_card,
          ← Fintype.card_coe (Finset.powersetCard #T_C (Finset.univ : Finset (Fin k)))]
        refine Fintype.card_congr
          ({ toFun := fun ⟨U, hU⟩ ↦
              ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩⟩
             invFun := fun ⟨U, hU⟩ ↦ ⟨U, (Finset.mem_powersetCard.mp hU).2⟩
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl } :
            {U : Finset (Fin k) // #U = #T_C} ≃
              (Finset.powersetCard #T_C (Finset.univ : Finset (Fin k)) : Type))
      rw [hcard_pow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine ⟨hmap_eq, hcard_eq, ?_⟩
    set B : Set Ω := {y : Ω | y ∈ orbit G x ∧
      standardSubset hJL hk horb φ hgiant y = standardSubset hJL hk horb φ hgiant x}
    constructor
    · intro hCB
      have hstabB : (stabilizer G B).map φ =
          φ.range ⊓ stabilizer (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x) :=
        thm_altquotient_block_stabilizer hJL hk horb φ hgiant x
      rw [← hCB, hmap_eq] at hstabB
      have hTx := standardSubset_spec hJL hk horb φ hgiant x
      have hT_eq : T_C = standardSubset hJL hk horb φ hgiant x := by
        apply Finset.Subset.antisymm hTC_sub
        refine obs_unique (by simp; omega) (by simp; omega) (by simp; omega) ?_
        intro σ ⟨hσalt, hσfix⟩
        have hmem :
            σ ∈ φ.range ⊓ stabilizer (Perm (Fin k)) (standardSubset hJL hk horb φ hgiant x) := by
          rw [← hstabB]
          have hmemC : σ ∈ (stabilizer G C).map φ := hTC_fix ⟨hσalt, hσfix⟩
          rwa [hmap_eq] at hmemC
        exact hmem.2
      exact hT_eq
    · intro hTeq
      ext y
      constructor
      · intro hyC
        have hyorb : y ∈ orbit G x := hCsub hyC
        obtain ⟨g, rfl⟩ := hyorb
        refine ⟨mem_orbit x g, ?_⟩
        have hgC : g ∈ stabilizer G C := hblock g ⟨g • x, Set.mem_inter
          (Set.smul_mem_smul_set hxC) hyC⟩
        have hgstab : T_C.image (φ g) = T_C := by
          have : g ∈ H_T := hGC_eq_HT ▸ hgC
          exact this
        rw [standardSubset_smul hJL hk horb φ hgiant g x, ← hTeq, hgstab]
      · rintro ⟨⟨g, rfl⟩, hyT⟩
        have hgHT : g ∈ H_T := by
          change T_C.image (φ g) = T_C
          rw [hTeq, ← standardSubset_smul hJL hk horb φ hgiant g x, hyT]
        have hgC : g ∈ stabilizer G C := hGC_eq_HT.symm ▸ hgHT
        have : g • x ∈ g • C := Set.smul_mem_smul_set hxC
        rwa [mem_stabilizer_iff.mp hgC] at this
  · intro U ⟨hUlt, _, _, hUfix, hUstab, _⟩
    exact hTC_uniq U ⟨hUlt, by rwa [hstab_eq], by rwa [hstab_eq]⟩

end Papers.arxiv_1512_03547
