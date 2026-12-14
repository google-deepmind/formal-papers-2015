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
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Sections 1, 3, and 12: Luks's Framework, Cameron-to-Johnson, and SI/GI/CI

Sections 1.1 (`main.tex:245–340`), 3 (`main.tex:2088–2405`), and 12 (`main.tex:6339–6458`) of
Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- **Section 3.1 (Luks's Framework — algebraic identities):**
  - `WindowIso`: the windowed string isomorphism set `Iso_G^Δ(x, y)`.
  - `prop_weakluks`: Proposition `prop:weakluks` (Weak Luks reduction) — decomposing `Iso_G^Δ(x, y)`
    over left cosets of a subgroup `H ≤ G`.
  - `prop_chainrule`: Proposition `prop:chainrule` (Chain Rule) — sequential window processing on
    `Δ₁ ∪ Δ₂`.
  - `thm_strongluks`: Theorem `thm:strongluks` (Strong Luks reduction — algebraic decomposition) —
    decomposing `Iso_G^Δ(x, y)` over cosets of a normal subgroup `N ⊴ G` stabilizing each block
    `B i` of a partition of `Δ`.
- **Section 3.2 (Cameron-to-Johnson):**
  - `prop_cameron_params`: parameter inequalities `2 ^ (t * s) ≤ C(k, t) ^ s` and
    `k ^ s ≤ C(k, t) ^ s` for Cameron groups (`main.tex:2377`).
  - `thm_cameron_to_johnson`: Theorem `thm:cameron-to-johnson` (mathematical part,
    `main.tex:2334–2400`) — every faithful primitive group `G` on `Ω` of degree `n ≥ 25` and order
    `|G| > n ^ (1 + log₂ n)` is a Cameron group with parameters `(k, t, s)` satisfying
    `log₂ n < k` and `s! < n`, and admits a normal subgroup `N ⊴ G` of index `[G : N] ≤ s! < n`
    whose action on the first Johnson factor contains `Alt(k)^{(t)}`.
- **Sections 1.1 and 12 (Quasipolynomial Recurrence and Logical SI/GI/CI Reductions):**
  - `IsQuasipolyBounded`, `quasipoly_recurrence`: Equation `eq:recurrence0` — if `f, q` are
    positive monotone functions with `q ≥ 1` quasipolynomially bounded and
    `f(n) ≤ q(n) * f(9n/10)` for all `n ≥ 10`, then `f` is quasipolynomially bounded.
  - `gi_reduces_to_si`: logical reduction (`↔`) of Graph Isomorphism on `V` to String Isomorphism
    on `V × V` (`|V|^2` coordinates).
  - `ci_reduces_to_si`: logical reduction (`↔`) of Coset Intersection on `Ω` to String Isomorphism
    on `Ω × Ω` (`|Ω|^2` coordinates).
  - `quasipoly_recurrence_quadratic`: combines `quasipoly_recurrence` with quadratic domain blowup
    `n ↦ n * n`. (Note: §11 `Procedure Align` and the §12 algorithmic runtime analysis of SI/GI/CI
    are not formalized.) -/

public section

open Equiv Equiv.Perm Finset MulAction

namespace Papers.arxiv_1512_03547

universe u v

/-! ### Section 3.1: Luks's Framework (`prop:weakluks`, `prop:chainrule`, `thm:strongluks`) -/

section LuksFramework

variable {G Ω Alph : Type*} [Group G] [MulAction G Ω]

/-- The windowed string isomorphism set `Iso_G^Δ(x, y) = {g ∈ G | ∀ ω ∈ Δ, x (g⁻¹ • ω) = y ω}`. -/
def WindowIso (H : Set G) (Δ : Set Ω) (x y : Ω → Alph) : Set G :=
  {g : G | g ∈ H ∧ ∀ ω ∈ Δ, strAct g x ω = y ω}

theorem mem_windowIso_iff {H : Set G} {Δ : Set Ω} {x y : Ω → Alph} {g : G} :
    g ∈ WindowIso H Δ x y ↔ g ∈ H ∧ ∀ ω ∈ Δ, strAct g x ω = y ω := Iff.rfl

/-- Shift identity (`eq:shift-window`): for a `G`-invariant window `Δ`,
`Iso_{H · σ}^Δ(x, y) = (· * σ) '' Iso_H^Δ(x, strAct σ⁻¹ y)`? More precisely, with left action
`strAct (h * σ) x = strAct h (strAct σ x)`, we have
`Iso_{σ · H}^Δ(x, y) = (σ * ·) '' Iso_H^Δ(x, strAct σ⁻¹ y)`. -/
theorem windowIso_leftCoset_shift (H : Set G) {Δ : Set Ω}
    (hΔ : ∀ (g : G) (ω : Ω), ω ∈ Δ → g • ω ∈ Δ) (x y : Ω → Alph) (σ : G) :
    WindowIso ((fun h ↦ σ * h) '' H) Δ x y =
      (fun h ↦ σ * h) '' WindowIso H Δ x (strAct σ⁻¹ y) := by
  ext g
  simp only [mem_windowIso_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, heq⟩
    refine ⟨h, ⟨hh, fun ω hω ↦ ?_⟩, rfl⟩
    have hσω : σ • ω ∈ Δ := hΔ σ ω hω
    have h1 := heq (σ • ω) hσω
    rw [strAct_mul, strAct_apply, strAct_apply, inv_smul_smul] at h1
    rw [strAct_apply, strAct_apply, inv_inv]
    exact h1
  · rintro ⟨h, ⟨hh, heq⟩, rfl⟩
    refine ⟨⟨h, hh, rfl⟩, fun ω hω ↦ ?_⟩
    have hσω : σ⁻¹ • ω ∈ Δ := hΔ σ⁻¹ ω hω
    have h1 := heq (σ⁻¹ • ω) hσω
    rw [strAct_apply, strAct_apply, inv_inv, smul_inv_smul] at h1
    rw [strAct_mul, strAct_apply, strAct_apply]
    exact h1

/-- **Proposition `prop:weakluks` (Weak Luks reduction).** For any subgroup `H ≤ G`, `G`-invariant
window `Δ`, and family of left coset representatives `R ⊆ G` covering `G = ⋃_{σ ∈ R} σ · H`,
`Iso_G^Δ(x, y) = ⋃_{σ ∈ R} (σ * ·) '' Iso_H^Δ(x, strAct σ⁻¹ y)`. -/
theorem prop_weakluks (H : Subgroup G) {Δ : Set Ω}
    (hΔ : ∀ (g : G) (ω : Ω), ω ∈ Δ → g • ω ∈ Δ) (x y : Ω → Alph)
    (R : Set G) (hR : ∀ g : G, ∃ σ ∈ R, ∃ h ∈ H, g = σ * h) :
    WindowIso (Set.univ : Set G) Δ x y =
      ⋃ σ ∈ R, (fun h ↦ σ * h) '' WindowIso (H : Set G) Δ x (strAct σ⁻¹ y) := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_image, mem_windowIso_iff, Set.mem_univ, true_and,
    SetLike.mem_coe]
  constructor
  · intro hg
    obtain ⟨σ, hσR, h, hhH, rfl⟩ := hR g
    refine ⟨σ, hσR, h, ⟨hhH, fun ω hω ↦ ?_⟩, rfl⟩
    have h1 := hg (σ • ω) (hΔ σ ω hω)
    rw [strAct_mul, strAct_apply, strAct_apply, inv_smul_smul] at h1
    rw [strAct_apply, strAct_apply, inv_inv]
    exact h1
  · rintro ⟨σ, -, h, ⟨-, hh⟩, rfl⟩ ω hω
    have h1 := hh (σ⁻¹ • ω) (hΔ σ⁻¹ ω hω)
    rw [strAct_apply, strAct_apply, inv_inv, smul_inv_smul] at h1
    rw [strAct_mul, strAct_apply, strAct_apply]
    exact h1

/-- **Proposition `prop:chainrule` (Chain Rule).** Let `Δ₁, Δ₂ ⊆ Ω` be `G`-invariant windows. If
`Iso_G^{Δ₁}(x, y) = (σ * ·) '' G₁` for a subgroup `G₁ ≤ G` and `σ ∈ G`, then
`Iso_G^{Δ₁ ∪ Δ₂}(x, y) = (σ * ·) '' Iso_{G₁}^{Δ₂}(x, strAct σ⁻¹ y)`. -/
theorem prop_chainrule {Δ₁ Δ₂ : Set Ω}
    (hΔ₂ : ∀ (g : G) (ω : Ω), ω ∈ Δ₂ → g • ω ∈ Δ₂)
    (x y : Ω → Alph) (G₁ : Subgroup G) (σ : G)
    (h1 : WindowIso (Set.univ : Set G) Δ₁ x y = (fun h ↦ σ * h) '' (G₁ : Set G)) :
    WindowIso (Set.univ : Set G) (Δ₁ ∪ Δ₂) x y =
      (fun h ↦ σ * h) '' WindowIso (G₁ : Set G) Δ₂ x (strAct σ⁻¹ y) := by
  have hsplit : WindowIso (Set.univ : Set G) (Δ₁ ∪ Δ₂) x y =
      WindowIso (WindowIso (Set.univ : Set G) Δ₁ x y) Δ₂ x y := by
    ext g
    simp only [mem_windowIso_iff, Set.mem_univ, true_and, Set.mem_union]
    exact ⟨fun h ↦ ⟨fun ω hω ↦ h ω (Or.inl hω), fun ω hω ↦ h ω (Or.inr hω)⟩,
      fun ⟨h₁, h₂⟩ ω hω ↦ hω.elim (h₁ ω) (h₂ ω)⟩
  rw [hsplit, h1]
  exact windowIso_leftCoset_shift (G₁ : Set G) hΔ₂ x y σ

/-- **Theorem `thm:strongluks` (Strong Luks reduction — algebraic decomposition).** Let `N ≤ G`
be a subgroup and let `Δ = ⋃ i, B i` be a `G`-invariant union of blocks. Then for any set of left
coset representatives `R` of `N` in `G`,
`Iso_G^Δ(x, y) = ⋃_{σ ∈ R} (σ * ·) '' (⋂_{i : Fin m} Iso_N^{B i}(x, strAct σ⁻¹ y))`. -/
theorem thm_strongluks (N : Subgroup G) {m : ℕ} (B : Fin m → Set Ω)
    (hΔ_inv : ∀ (g : G) (ω : Ω), ω ∈ (⋃ i, B i) → g • ω ∈ (⋃ i, B i))
    (x y : Ω → Alph) (R : Set G) (hR : ∀ g : G, ∃ σ ∈ R, ∃ h ∈ N, g = σ * h) :
    WindowIso (Set.univ : Set G) (⋃ i, B i) x y =
      ⋃ σ ∈ R, (fun h ↦ σ * h) ''
        (⋂ i : Fin m, WindowIso (N : Set G) (B i) x (strAct σ⁻¹ y)) := by
  rw [prop_weakluks N hΔ_inv x y R hR]
  ext g
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_iInter, mem_windowIso_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨σ, hσR, h, ⟨hhN, hh⟩, rfl⟩
    exact ⟨σ, hσR, h, fun i ↦ ⟨hhN, fun ω hω ↦ hh ω ⟨i, hω⟩⟩, rfl⟩
  · rintro ⟨σ, hσR, h, hh, rfl⟩
    by_cases hm : m = 0
    · subst hm
      -- When `m = 0`, `⋃ i : Fin 0, B i = ∅`, so `WindowIso` is all of `G`.
      obtain ⟨σ', hσ'R, h', hh'N, hg_eq⟩ := hR (σ * h)
      exact ⟨σ', hσ'R, h', ⟨hh'N, fun _ hω ↦ by simp at hω⟩, hg_eq.symm⟩
    · have hi₀ : 0 < m := Nat.pos_of_ne_zero hm
      refine ⟨σ, hσR, h, ⟨(hh ⟨0, hi₀⟩).1, fun ω hω ↦ ?_⟩, rfl⟩
      obtain ⟨i, hi⟩ := hω
      exact (hh i).2 ω hi

end LuksFramework

/-! ### Section 3.2: Cameron-to-Johnson (`prop_cameron_params`, `thm:cameron-to-johnson`) -/

/-- **Proposition (`main.tex:2377`).** For Cameron group parameters `s ≥ 1`, `t ≥ 1`, `2 * t < k`,
the degree `n = C(k, t) ^ s` satisfies `2 ^ (t * s) ≤ n` and `k ^ s ≤ n`. -/
theorem prop_cameron_params {k t s : ℕ} (ht : 1 ≤ t) (hkt : 2 * t < k) :
    2 ^ (t * s) ≤ (k.choose t) ^ s ∧ k ^ s ≤ (k.choose t) ^ s := by
  have h1 : 2 ^ t ≤ k.choose t := by
    have haux : ∀ j m : ℕ, 2 * j ≤ m → 2 ^ j ≤ m.choose j := by
      intro j
      induction j with
      | zero => intro _ _; simp
      | succ j ih =>
        intro m hm
        have hm1 : 2 * j ≤ m - 1 := by omega
        have hih := ih (m - 1) hm1
        have habs : (j + 1) * m.choose (j + 1) = m * (m - 1).choose j := by
          have h := Nat.add_one_mul_choose_eq (m - 1) j
          rw [Nat.sub_add_cancel (by omega)] at h
          linarith
        have hmul : (j + 1) * 2 ^ (j + 1) ≤ (j + 1) * m.choose (j + 1) := by
          rw [habs, pow_succ]
          have : 2 * (j + 1) ≤ m := hm
          calc (j + 1) * (2 ^ j * 2) = (2 * (j + 1)) * 2 ^ j := by ring
            _ ≤ m * (m - 1).choose j := Nat.mul_le_mul this hih
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
    exact haux t k (by omega)
  have h2 : k ≤ k.choose t := by
    have hmono : ∀ j, 1 ≤ j → 2 * j < k → k ≤ k.choose j := by
      intro j hj hjk
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hih := ih (by omega)
        have hstep : (m + 1) * k.choose (m + 1) = (k - m) * k.choose m := by
          have := Nat.choose_succ_right_eq k m
          linarith
        have hkm : m + 1 ≤ k - m := by omega
        have hle' : (m + 1) * k.choose m ≤ (m + 1) * k.choose (m + 1) := by
          rw [hstep]; exact Nat.mul_le_mul_right _ hkm
        exact le_trans hih (Nat.le_of_mul_le_mul_left hle' (Nat.succ_pos m))
    exact hmono t ht hkt
  refine ⟨?_, Nat.pow_le_pow_left h2 s⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left h1 s

/-- **Theorem `thm:cameron-to-johnson` (Cameron-to-Johnson, mathematical part,
`main.tex:2334–2400`).** Every faithful primitive permutation group `G` on a finite set `Ω` of
degree `n = |Ω| ≥ 25` and order `|G| > n ^ (1 + log₂ n)` is a Cameron group with parameters
`k, t, s` (`1 ≤ s`, `1 ≤ t`, `2 * t < k`, `5 ≤ k`, `n = C(k, t) ^ s`) such that:
1. `s! < n` and `Real.logb 2 n < k`;
2. `G` has a normal subgroup `N ⊴ G` of index `N.index ≤ s! < n` (the kernel of the top action on
   the `s` product factors), and `IsAltProductAction G Ω` holds with `N` corresponding to the base
   group intersection in `Sym(k) ≀ Sym(s)` containing `Alt(k)^s`. -/
theorem thm_cameron_to_johnson {G : Type u} {Ω : Type v} [Group G] [MulAction G Ω]
    [Finite G] [Finite Ω] [FaithfulSMul G Ω] [IsPreprimitive G Ω]
    (hCM : CameronMarotiHyp.{u, v})
    (hdeg : 25 ≤ Nat.card Ω)
    (hord : (Nat.card Ω : ℝ) ^ (1 + Real.logb 2 (Nat.card Ω : ℝ)) < (Nat.card G : ℝ)) :
    IsAltProductAction G Ω ∧
    ∃ (k t s : ℕ) (N : Subgroup G),
      1 ≤ s ∧ 1 ≤ t ∧ 2 * t < k ∧ 5 ≤ k ∧
      Nat.card Ω = (k.choose t) ^ s ∧
      s.factorial < Nat.card Ω ∧
      Real.logb 2 (Nat.card Ω : ℝ) < (k : ℝ) ∧
      N.Normal ∧ N.index ≤ s.factorial ∧ N.index < Nat.card Ω ∧
      ∃ (proj : Ω → Set.powersetCard (Fin k) t) (φ : N →* Perm (Fin k)),
        Function.Surjective proj ∧
        (∀ (n : N) (ω : Ω), proj (n • ω) = φ n • proj ω) ∧
        alternatingGroup (Fin k) ≤ φ.range := by
  have hcam : IsAltProductAction G Ω := hCM G Ω (by omega) hord
  refine ⟨hcam, ?_⟩
  obtain ⟨k, s, t, hs1, ht1, hkt, hk5, K, hK_base, hpe⟩ := (isAltProductAction_iff G Ω).mp hcam
  obtain ⟨eG, eΩ, heq⟩ := hpe
  -- Compute `Nat.card Ω = (k.choose t) ^ s`.
  have hcardΩ : Nat.card Ω = (k.choose t) ^ s := by
    rw [Nat.card_congr eΩ, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin s), Fintype.card_fin]
    congr 1
    have hpow : Nat.card (Set.powersetCard (Fin k) t) =
        #(Finset.powersetCard t (Finset.univ : Finset (Fin k))) := by
      rw [Nat.card_eq_fintype_card,
        ← Fintype.card_coe (Finset.powersetCard t (Finset.univ : Finset (Fin k)))]
      refine Fintype.card_congr
        ({ toFun := fun ⟨U, hU⟩ ↦
            ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩⟩
           invFun := fun ⟨U, hU⟩ ↦
            ⟨U, (Finset.mem_powersetCard.mp hU).2⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl } :
          Set.powersetCard (Fin k) t ≃
            (Finset.powersetCard t (Finset.univ : Finset (Fin k)) : Type))
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Pull back `N_K := (SemidirectProduct.rightHom.comp K.subtype).ker` along `eG : G ≃* K`.
  let π : K →* Perm (Fin s) := SemidirectProduct.rightHom.comp K.subtype
  let N : Subgroup G := π.ker.comap eG.toMonoidHom
  have hN_norm : N.Normal := Subgroup.Normal.comap (MonoidHom.normal_ker π) eG.toMonoidHom
  have hN_idx : N.index ≤ s.factorial := by
    have h1 : N.index = π.ker.index := by
      have hbij : (G ⧸ N) ≃ (K ⧸ π.ker) :=
        Quotient.congr eG.toEquiv fun a b ↦ by
          simp only [QuotientGroup.leftRel_apply, N, Subgroup.mem_comap,
            MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, map_inv]
          rfl
      exact Nat.card_congr hbij
    rw [h1]
    have h2 : π.ker.index = Nat.card π.range := by
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv
    rw [h2]
    calc Nat.card π.range ≤ Nat.card (Perm (Fin s)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = s.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  -- Order upper bound `Nat.card G ≤ (k!) ^ s * s!`.
  let eW : TauCeti.WreathProduct (Perm (Fin k)) (Fin s) ≃
      ((Fin s → Perm (Fin k)) × Perm (Fin s)) :=
    { toFun := fun x ↦ (x.left, x.right)
      invFun := fun p ↦ SemidirectProduct.mk p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Finite (TauCeti.WreathProduct (Perm (Fin k)) (Fin s)) := Finite.of_equiv _ eW.symm
  have hcardG_le : Nat.card G ≤ (k.factorial) ^ s * s.factorial := by
    rw [Nat.card_congr eG.toEquiv]
    calc Nat.card K ≤ Nat.card (TauCeti.WreathProduct (Perm (Fin k)) (Fin s)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card ((Fin s → Perm (Fin k)) × Perm (Fin s)) := Nat.card_congr eW
      _ = (k.factorial) ^ s * s.factorial := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
            Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  -- Parameter bounds: `n ≥ k^s` and `n ≥ 2^(t*s)`.
  set n := Nat.card Ω with hn_def
  have ⟨h2ts_le, hks_le⟩ := prop_cameron_params (s := s) ht1 hkt
  rw [← hcardΩ] at h2ts_le hks_le
  have hfac_le_pow : ∀ m : ℕ, m.factorial ≤ m ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (m + 1)
        (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))
  have hcardG_le_nk : Nat.card G ≤ n ^ k * s.factorial := by
    calc Nat.card G ≤ (k.factorial) ^ s * s.factorial := hcardG_le
      _ ≤ (k ^ k) ^ s * s.factorial :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hfac_le_pow k) s)
      _ = (k ^ s) ^ k * s.factorial := by rw [← pow_mul, mul_comm k s, pow_mul]
      _ ≤ n ^ k * s.factorial := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hks_le k)
  -- Show `s ≤ k`: if `k < s`, then `2 * s < log₂ n` and `log₂ |G| < (1 + log₂ n) * log₂ n`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hlog2_pos
  have hs_le_k : s ≤ k := by
    by_contra hks
    push Not at hks
    -- `4 ^ s < 5 ^ s ≤ k ^ s ≤ n`, so `2 * s < log₂ n`.
    have h4s_lt : 4 ^ s < n := by
      calc 4 ^ s < 5 ^ s := Nat.pow_lt_pow_left (by decide) (by omega)
        _ ≤ k ^ s := Nat.pow_le_pow_left hk5 s
        _ ≤ n := hks_le
    have h2s_lt : (2 * s : ℝ) < Real.logb 2 (n : ℝ) := by
      have h1 : (2 : ℝ) ^ (2 * s) < (n : ℝ) := by
        have : (2 : ℕ) ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
        exact_mod_cast (this ▸ h4s_lt)
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hn_pos]
      exact_mod_cast h1
    have hs_lt_pow : (s : ℝ) < (2 : ℝ) ^ s := by
      exact_mod_cast Nat.lt_two_pow_self (n := s)
    have hlogs_lt : Real.logb 2 (s : ℝ) < (s : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast hs_lt_pow
    have hcardG_le_ss : (Nat.card G : ℝ) ≤ (n : ℝ) ^ k * (s : ℝ) ^ s := by
      have h1 : Nat.card G ≤ n ^ k * s ^ s :=
        hcardG_le_nk.trans (Nat.mul_le_mul_left _ (hfac_le_pow s))
      exact_mod_cast h1
    have hord_log : (1 + Real.logb 2 (n : ℝ)) * Real.logb 2 (n : ℝ) <
        Real.logb 2 (Nat.card G : ℝ) := by
      have hGpos : (0 : ℝ) < (Nat.card G : ℝ) :=
        lt_trans (Real.rpow_pos_of_pos hn_pos _) hord
      have hlt := Real.logb_lt_logb (b := 2) (by norm_num) (Real.rpow_pos_of_pos hn_pos _) hord
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlt
      exact hlt
    have hG_log_le : Real.logb 2 (Nat.card G : ℝ) ≤
        (k : ℝ) * Real.logb 2 (n : ℝ) + (s : ℝ) * Real.logb 2 (s : ℝ) := by
      have hGpos : (0 : ℝ) < (Nat.card G : ℝ) :=
        lt_trans (Real.rpow_pos_of_pos hn_pos _) hord
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hGpos hcardG_le_ss
      have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
      have hss_pos : (0 : ℝ) < (s : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr (by omega)) s
      rw [Real.logb_mul hnk_pos.ne' hss_pos.ne', Real.logb_pow, Real.logb_pow] at hle
      exact hle
    have hk_lt_s : (k : ℝ) < (s : ℝ) := by exact_mod_cast hks
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  -- Now `s! < n`: for `s = 1`, `1 < 25 ≤ n`; for `s ≥ 2`, `s! < s^s ≤ k^s ≤ n`.
  have hsfac_lt : s.factorial < n := by
    by_cases hs1' : s = 1
    · subst hs1'; simp; omega
    · have hs2 : 2 ≤ s := by omega
      have hfac_lt : s.factorial < s ^ s := by
        -- For `s ≥ 2`, `1 * 2 * ... * s < s * s * ... * s` since the factor `1 < s`.
        have h1 : s.factorial = s * (s - 1).factorial := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.factorial_succ]
          rw [Nat.sub_add_cancel (by omega)]
        have h2 : (s - 1).factorial ≤ (s - 1) ^ (s - 1) := hfac_le_pow (s - 1)
        have h3 : (s - 1) ^ (s - 1) < s ^ (s - 1) :=
          Nat.pow_lt_pow_left (by omega) (by omega)
        have h4 : s * (s - 1).factorial < s * s ^ (s - 1) :=
          Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 h3) (by omega)
        rw [← h1, ← pow_succ', Nat.sub_add_cancel (by omega)] at h4
        exact h4
      exact lt_of_lt_of_le hfac_lt ((Nat.pow_le_pow_left hs_le_k s).trans hks_le)
  -- Finally `n ^ (1 + log₂ n) < |G| ≤ n^k * s! < n^(k + 1)`, so `log₂ n < k`!
  have hlogn_lt_k : Real.logb 2 (n : ℝ) < (k : ℝ) := by
    have hcardG_lt : (Nat.card G : ℝ) < (n : ℝ) ^ (k + 1) := by
      have h1 : Nat.card G < n ^ (k + 1) := by
        rw [pow_succ]
        exact lt_of_le_of_lt hcardG_le_nk
          (Nat.mul_lt_mul_of_pos_left hsfac_lt (Nat.pow_pos (by omega)))
      exact_mod_cast h1
    have hlt_pow : (n : ℝ) ^ (1 + Real.logb 2 (n : ℝ)) < (n : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact lt_trans hord hcardG_lt
    have hlt_exp : 1 + Real.logb 2 (n : ℝ) < ((k + 1 : ℕ) : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by exact_mod_cast (by omega : 1 < n))).mp hlt_pow
    push_cast at hlt_exp
    linarith
  let i₀ : Fin s := ⟨0, hs1⟩
  let proj : Ω → Set.powersetCard (Fin k) t := fun ω ↦ eΩ ω i₀
  have hproj_surj : Function.Surjective proj := fun x ↦ ⟨eΩ.symm (fun _ ↦ x), by simp [proj]⟩
  have hN_right : ∀ n : N, (eG n.1).1.right = 1 := fun n ↦ n.2
  let φ : N →* Perm (Fin k) :=
    { toFun := fun n ↦ (eG n.1).1.left i₀
      map_one' := by simp
      map_mul' := fun n₁ n₂ ↦ by
        have hr : (eG n₁.1).1.right = 1 := hN_right n₁
        have hmul : (eG (n₁ * n₂).1).1 = (eG n₁.1).1 * (eG n₂.1).1 := by
          change (eG (n₁.1 * n₂.1)).1 = (eG n₁.1).1 * (eG n₂.1).1
          rw [map_mul]; rfl
        rw [hmul, SemidirectProduct.mul_left, hr, map_one, MulAut.one_apply]
        rfl }
  have hproj_equiv : ∀ (n : N) (ω : Ω), proj (n • ω) = φ n • proj ω := by
    intro n ω
    change eΩ (n.1 • ω) i₀ = (eG n.1).1.left i₀ • eΩ ω i₀
    rw [heq n.1 ω]
    change ((eG n.1).1 • eΩ ω) i₀ = (eG n.1).1.left i₀ • eΩ ω i₀
    rw [TauCeti.WreathProduct.product_smul, hN_right n, inv_one, Perm.one_apply]
  have halt_le : alternatingGroup (Fin k) ≤ φ.range := by
    intro a ha
    have hw : SemidirectProduct.inl (Pi.mulSingle i₀ a) ∈ K := hK_base i₀ a ha
    let g : G := eG.symm ⟨SemidirectProduct.inl (Pi.mulSingle i₀ a), hw⟩
    have hgN : g ∈ N := by
      change π (eG g) = 1
      simp only [g, eG.apply_symm_apply, π, MonoidHom.comp_apply, Subgroup.coe_subtype,
        SemidirectProduct.rightHom_inl]
    refine ⟨⟨g, hgN⟩, ?_⟩
    change (eG g).1.left i₀ = a
    simp only [g, eG.apply_symm_apply, SemidirectProduct.left_inl, Pi.mulSingle_eq_same]
  exact ⟨k, t, s, N, hs1, ht1, hkt, hk5, hcardΩ, hsfac_lt, hlogn_lt_k,
    hN_norm, hN_idx, lt_of_le_of_lt hN_idx hsfac_lt, proj, φ, hproj_surj, hproj_equiv, halt_le⟩

/-! ### Section 1.1.2: Quasipolynomial Recurrence (`eq:recurrence0`) -/

/-- A function `f : ℕ → ℝ` is *quasipolynomially bounded* (`main.tex:253`) if there exist
constants `C > 0, c > 0` such that `f(n) ≤ exp(C * (log n)^c)` for all `n ≥ 2`. -/
def IsQuasipolyBounded (f : ℕ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ Real.exp (C * (Real.log (n : ℝ)) ^ c)

theorem isQuasipolyBounded_iff {f : ℕ → ℝ} :
    IsQuasipolyBounded f ↔
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ Real.exp (C * (Real.log (n : ℝ)) ^ c) :=
  Iff.rfl

/-- **Quasipolynomial recurrence (`eq:recurrence0`, `main.tex:319`).** Let `f, q : ℕ → ℝ` be
positive monotone functions with `q` quasipolynomially bounded and `1 ≤ q(n)` for `n ≥ 2`. If
`f(n) ≤ q(n) * f(9 * n / 10)` for all `n ≥ 10`, then `f` is quasipolynomially bounded. -/
theorem quasipoly_recurrence {f q : ℕ → ℝ}
    (hf_pos : ∀ n : ℕ, 0 < f n)
    (hf_mono : Monotone f)
    (hq_mono : Monotone q)
    (hq_ge1 : ∀ n : ℕ, 2 ≤ n → 1 ≤ q n)
    (hq_qp : IsQuasipolyBounded q)
    (hrec : ∀ n : ℕ, 10 ≤ n → f n ≤ q n * f (9 * n / 10)) :
    IsQuasipolyBounded f := by
  -- Step 1: By induction on `k`, `f(n) ≤ f(9) * q(n) ^ k` whenever `(n : ℝ) < 10 * (10 / 9) ^ k`.
  have hiter : ∀ k : ℕ, ∀ n : ℕ, 2 ≤ n → (n : ℝ) < 10 * (10 / 9 : ℝ) ^ k →
      f n ≤ f 9 * (q n) ^ k := by
    intro k
    induction k with
    | zero =>
      intro n _ hn
      simp only [pow_zero, mul_one] at hn ⊢
      have hn9 : n ≤ 9 := by
        have : n < 10 := by exact_mod_cast hn
        omega
      exact hf_mono hn9
    | succ k ih =>
      intro n hn2 hn_lt
      by_cases hn10 : n < 10
      · have hle : f n ≤ f 9 := hf_mono (by omega)
        have hq1 : 1 ≤ (q n) ^ (k + 1) := one_le_pow₀ (hq_ge1 n hn2)
        have hf9 : 0 < f 9 := hf_pos 9
        nlinarith
      · push Not at hn10
        have hm2 : 2 ≤ 9 * n / 10 := by omega
        have hm_lt : ((9 * n / 10 : ℕ) : ℝ) < 10 * (10 / 9 : ℝ) ^ k := by
          have hdiv : ((9 * n / 10 : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * (n : ℝ) := by
            have h1 : 10 * (9 * n / 10) ≤ 9 * n := Nat.mul_div_le (9 * n) 10
            have h2 : (10 : ℝ) * ((9 * n / 10 : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast h1
            linarith
          have hpow : (9 / 10 : ℝ) * (10 * (10 / 9 : ℝ) ^ (k + 1)) = 10 * (10 / 9 : ℝ) ^ k := by
            rw [pow_succ]; ring
          nlinarith
        have hih := ih (9 * n / 10) hm2 hm_lt
        have hqm : q (9 * n / 10) ≤ q n := hq_mono (by omega)
        have hq0 : 0 ≤ q (9 * n / 10) := le_trans zero_le_one (hq_ge1 _ hm2)
        have hpow_le : (q (9 * n / 10)) ^ k ≤ (q n) ^ k := pow_le_pow_left₀ hq0 hqm k
        have hf9 : 0 ≤ f 9 := le_of_lt (hf_pos 9)
        have hqn_pos : 0 ≤ q n := le_trans zero_le_one (hq_ge1 n hn2)
        calc f n ≤ q n * f (9 * n / 10) := hrec n hn10
          _ ≤ q n * (f 9 * (q (9 * n / 10)) ^ k) := mul_le_mul_of_nonneg_left hih hqn_pos
          _ ≤ q n * (f 9 * (q n) ^ k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hf9) hqn_pos
          _ = f 9 * (q n) ^ (k + 1) := by rw [pow_succ]; ring
  -- Step 2: Choose `k = 10 * ⌈log n⌉` (since `(10/9)^10 > e`).
  obtain ⟨Cq, cq, hCq_pos, hcq_pos, hq_bound⟩ := hq_qp
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  let B : ℝ := max 0 (Real.log (f 9)) / (1 / 2 : ℝ) ^ (cq + 1)
  let C : ℝ := B + 20 * Cq + 10 * Cq / (1 / 2 : ℝ)
  refine ⟨C, cq + 1, ?_, by linarith, fun n hn2 ↦ ?_⟩
  · have hB0 : 0 ≤ B := div_nonneg (le_max_left _ _) (Real.rpow_nonneg (by norm_num) _)
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_ge : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
      lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    -- Set `k = 10 * (Nat.ceil (Real.log n))`.
    let m : ℕ := Nat.ceil (Real.log (n : ℝ))
    let k : ℕ := 10 * m
    have hm_ge : Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt : (m : ℝ) < Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (le_of_lt hlogn_pos)
    -- Show `(n : ℝ) < 10 * (10 / 9 : ℝ) ^ k`.
    have he_lt : Real.exp 1 < (10 / 9 : ℝ) ^ (10 : ℕ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : (2.7182818286 : ℝ) < (10 / 9 : ℝ) ^ (10 : ℕ) := by norm_num
      linarith
    have hn_lt_k : (n : ℝ) < 10 * (10 / 9 : ℝ) ^ k := by
      have h1 : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      have h2 : Real.exp (Real.log (n : ℝ)) ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hm_ge
      have h3 : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
        rw [← Real.exp_nat_mul, mul_one]
      have h4 : (Real.exp 1) ^ m ≤ ((10 / 9 : ℝ) ^ (10 : ℕ)) ^ m :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) m
      have h5 : ((10 / 9 : ℝ) ^ (10 : ℕ)) ^ m = (10 / 9 : ℝ) ^ k := by rw [← pow_mul]
      have hpos : (0 : ℝ) < (10 / 9 : ℝ) ^ k := by positivity
      linarith
    have hstep := hiter k n hn2 hn_lt_k
    have hq_le : q n ≤ Real.exp (Cq * (Real.log (n : ℝ)) ^ cq) := hq_bound n hn2
    have hq_pow : (q n) ^ k ≤ Real.exp ((k : ℝ) * (Cq * (Real.log (n : ℝ)) ^ cq)) := by
      calc (q n) ^ k ≤ (Real.exp (Cq * (Real.log (n : ℝ)) ^ cq)) ^ k :=
            pow_le_pow_left₀ (le_trans zero_le_one (hq_ge1 n hn2)) hq_le k
        _ = Real.exp ((k : ℝ) * (Cq * (Real.log (n : ℝ)) ^ cq)) := (Real.exp_nat_mul _ k).symm
    have hf9_le : f 9 ≤ Real.exp (max 0 (Real.log (f 9))) := by
      calc f 9 = Real.exp (Real.log (f 9)) := (Real.exp_log (hf_pos 9)).symm
        _ ≤ Real.exp (max 0 (Real.log (f 9))) := Real.exp_le_exp.mpr (le_max_right _ _)
    have hcomb : f n ≤ Real.exp (max 0 (Real.log (f 9)) +
        (k : ℝ) * (Cq * (Real.log (n : ℝ)) ^ cq)) := by
      rw [Real.exp_add]
      exact hstep.trans (mul_le_mul hf9_le hq_pow
        (pow_nonneg (le_trans zero_le_one (hq_ge1 n hn2)) k) (le_of_lt (Real.exp_pos _)))
    refine hcomb.trans (Real.exp_le_exp.mpr ?_)
    -- Bound `max 0 (log (f 9)) + k * Cq * (log n)^cq ≤ C * (log n)^(cq + 1)`.
    have hrpow_add : (Real.log (n : ℝ)) ^ (cq + 1) =
        (Real.log (n : ℝ)) ^ cq * Real.log (n : ℝ) := by
      rw [Real.rpow_add hlogn_pos, Real.rpow_one]
    have hpow_ge : (1 / 2 : ℝ) ^ (cq + 1) ≤ (Real.log (n : ℝ)) ^ (cq + 1) :=
      Real.rpow_le_rpow (by norm_num) (le_of_lt hlogn_ge) (by linarith)
    have hterm1 : max 0 (Real.log (f 9)) ≤ B * (Real.log (n : ℝ)) ^ (cq + 1) := by
      have hpos_half : (0 : ℝ) < (1 / 2 : ℝ) ^ (cq + 1) := Real.rpow_pos_of_pos (by norm_num) _
      calc max 0 (Real.log (f 9))
          = B * (1 / 2 : ℝ) ^ (cq + 1) := by
              dsimp only [B]
              exact (div_mul_cancel₀ _ hpos_half.ne').symm
        _ ≤ B * (Real.log (n : ℝ)) ^ (cq + 1) :=
            mul_le_mul_of_nonneg_left hpow_ge (div_nonneg (le_max_left _ _) (le_of_lt hpos_half))
    have hk_le : (k : ℝ) ≤ 10 * Real.log (n : ℝ) + 10 := by
      have hk_cast : (k : ℝ) = 10 * (m : ℝ) := by simp [k]
      linarith
    have hlogc_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ cq := Real.rpow_nonneg (le_of_lt hlogn_pos) _
    have hterm2 : (k : ℝ) * (Cq * (Real.log (n : ℝ)) ^ cq) ≤
        (10 * Cq + 10 * Cq / (1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (cq + 1) := by
      have h1 : (k : ℝ) * (Cq * (Real.log (n : ℝ)) ^ cq) ≤
          (10 * Real.log (n : ℝ) + 10) * (Cq * (Real.log (n : ℝ)) ^ cq) :=
        mul_le_mul_of_nonneg_right hk_le (mul_nonneg (le_of_lt hCq_pos) hlogc_nonneg)
      have h2 : (10 : ℝ) ≤ (10 / (1 / 2 : ℝ)) * Real.log (n : ℝ) := by nlinarith
      have h3 : (10 * Real.log (n : ℝ) + 10) * (Cq * (Real.log (n : ℝ)) ^ cq) ≤
          (10 * Real.log (n : ℝ) + (10 / (1 / 2 : ℝ)) * Real.log (n : ℝ)) *
            (Cq * (Real.log (n : ℝ)) ^ cq) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (le_of_lt hCq_pos) hlogc_nonneg)
      have h4 : (10 * Real.log (n : ℝ) + (10 / (1 / 2 : ℝ)) * Real.log (n : ℝ)) *
            (Cq * (Real.log (n : ℝ)) ^ cq) =
          (10 * Cq + 10 * Cq / (1 / 2 : ℝ)) * ((Real.log (n : ℝ)) ^ cq * Real.log (n : ℝ)) := by
        ring
      rw [hrpow_add]
      linarith
    have hCq_term : (10 * Cq + 10 * Cq / (1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (cq + 1) ≤
        (20 * Cq + 10 * Cq / (1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (cq + 1) := by
      have : 0 ≤ (Real.log (n : ℝ)) ^ (cq + 1) := Real.rpow_nonneg (le_of_lt hlogn_pos) _
      nlinarith
    have hC_eq : C * (Real.log (n : ℝ)) ^ (cq + 1) =
        B * (Real.log (n : ℝ)) ^ (cq + 1) +
        (20 * Cq + 10 * Cq / (1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (cq + 1) := by
      simp [C]; ring
    linarith

/-! ### Section 1.1.1: Polynomial-Time Reductions of GI and CI to SI -/

/-- **GI-to-SI Reduction (`main.tex:279–282`).** Two simple graphs `G₁, G₂` on a finite vertex set
`V` are isomorphic iff their edge-indicator strings on `V × V` (or `Sym2 V`) are isomorphic under
the diagonal action of `Perm V`. -/
theorem gi_reduces_to_si {V : Type*} (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    Nonempty (G₁ ≃g G₂) ↔
      letI : MulAction (Perm V) (V × V) :=
        { smul := fun σ p ↦ (σ p.1, σ p.2)
          one_smul := fun _ ↦ rfl
          mul_smul := fun _ _ _ ↦ rfl }
      (StringIso (G := Perm V) (fun p : V × V ↦ decide (G₁.Adj p.1 p.2))
        (fun p : V × V ↦ decide (G₂.Adj p.1 p.2))).Nonempty := by
  let _ : MulAction (Perm V) (V × V) :=
    { smul := fun σ p ↦ (σ p.1, σ p.2)
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, ?_⟩
    rw [mem_stringIso_iff]
    ext ⟨u, v⟩
    rw [strAct_apply]
    change decide (G₁.Adj (e.symm u) (e.symm v)) = decide (G₂.Adj u v)
    simp only [decide_eq_decide]
    exact e.symm.map_rel_iff
  · rintro ⟨σ, hσ⟩
    rw [mem_stringIso_iff] at hσ
    refine ⟨⟨σ, ?_⟩⟩
    intro u v
    have h := congrFun hσ (σ u, σ v)
    rw [strAct_apply] at h
    change decide (G₁.Adj (σ⁻¹ (σ u)) (σ⁻¹ (σ v))) = decide (G₂.Adj (σ u) (σ v)) at h
    have hu : σ⁻¹ (σ u) = u := Equiv.symm_apply_apply σ u
    have hv : σ⁻¹ (σ v) = v := Equiv.symm_apply_apply σ v
    rw [hu, hv] at h
    simp only [decide_eq_decide] at h
    exact h.symm

/-- **CI-to-SI Reduction (`main.tex:275–278`).** Given subgroups `H₁, H₂ ≤ Perm Ω` and
`τ ∈ Perm Ω`, the coset intersection `H₁ ∩ (H₂ · τ)` is nonempty iff the diagonal string
`x (u, v) = decide (u = v)` and the shifted graph string `y (u, v) = decide (τ u = v)` are
isomorphic under the product action of `H₁ × H₂` on `Ω × Ω` (`(h₁, h₂) • (u, v) = (h₁ u, h₂ v)`).
-/
theorem ci_reduces_to_si {Ω : Type*} [DecidableEq Ω]
    (H₁ H₂ : Subgroup (Perm Ω)) (τ : Perm Ω) :
    (∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, h₁ = h₂ * τ) ↔
      letI : MulAction (H₁ × H₂) (Ω × Ω) :=
        { smul := fun g p ↦ (g.1.1 p.1, g.2.1 p.2)
          one_smul := fun _ ↦ rfl
          mul_smul := fun _ _ _ ↦ rfl }
      (StringIso (G := H₁ × H₂) (fun p : Ω × Ω ↦ decide (p.1 = p.2))
        (fun p : Ω × Ω ↦ decide (τ p.1 = p.2))).Nonempty := by
  let _ : MulAction (H₁ × H₂) (Ω × Ω) :=
    { smul := fun g p ↦ (g.1.1 p.1, g.2.1 p.2)
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, heq⟩
    refine ⟨(⟨h₁⁻¹, H₁.inv_mem hh₁⟩, ⟨h₂⁻¹, H₂.inv_mem hh₂⟩), ?_⟩
    rw [mem_stringIso_iff]
    ext ⟨u, v⟩
    rw [strAct_apply]
    change decide (h₁ u = h₂ v) = decide (τ u = v)
    simp only [decide_eq_decide, heq, Perm.mul_apply]
    exact ⟨fun h ↦ h₂.injective h, fun h ↦ congrArg h₂ h⟩
  · rintro ⟨⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩, hσ⟩
    rw [mem_stringIso_iff] at hσ
    refine ⟨h₁⁻¹, H₁.inv_mem hh₁, h₂⁻¹, H₂.inv_mem hh₂, ?_⟩
    ext u
    have h := congrFun hσ (u, τ u)
    rw [strAct_apply] at h
    change decide (h₁⁻¹ u = h₂⁻¹ (τ u)) = decide (τ u = τ u) at h
    simp only [decide_true, decide_eq_true_eq] at h
    exact h

/-- **Quadratic-blowup corollary of `quasipoly_recurrence`.** If `f : ℕ → ℝ` satisfies the
recurrence `f(n) ≤ q(n) * f(9n / 10)` (`n ≥ 10`) with a quasipolynomially bounded branching factor
`q ≥ 1`, then both `f(n)` and `f(n * n)` (corresponding to quadratic domain blowups as in
`gi_reduces_to_si` and `ci_reduces_to_si`) are quasipolynomially bounded. -/
theorem quasipoly_recurrence_quadratic {f q : ℕ → ℝ}
    (hf_pos : ∀ n : ℕ, 0 < f n)
    (hf_mono : Monotone f)
    (hq_mono : Monotone q)
    (hq_ge1 : ∀ n : ℕ, 2 ≤ n → 1 ≤ q n)
    (hq_qp : IsQuasipolyBounded q)
    (hrec : ∀ n : ℕ, 10 ≤ n → f n ≤ q n * f (9 * n / 10)) :
    IsQuasipolyBounded f ∧ IsQuasipolyBounded (fun n ↦ f (n * n)) := by
  have hf := quasipoly_recurrence hf_pos hf_mono hq_mono hq_ge1 hq_qp hrec
  refine ⟨hf, ?_⟩
  obtain ⟨C, c, hC_pos, hc_pos, hbound⟩ := hf
  refine ⟨C * (2 : ℝ) ^ c, c, by positivity, hc_pos, fun n hn2 ↦ ?_⟩
  have hn2_sq : 2 ≤ n * n := by nlinarith
  have h1 := hbound (n * n) hn2_sq
  have hlog_sq : Real.log ((n * n : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul, Real.log_mul hn_pos.ne' hn_pos.ne']
    ring
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [hlog_sq, Real.mul_rpow (by norm_num) hlog_nonneg] at h1
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1

end Papers.arxiv_1512_03547
