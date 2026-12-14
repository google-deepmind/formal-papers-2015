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
public import Papers.arxiv_1512_03547.Twins
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections 7.1–7.2: Resilience of Johnson Schemes and Bipartite Semiregular Defect

Sections 7.1–7.2 (`main.tex:3366–3522`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- **Section 7.1 (Resilience of Johnson schemes):**
  - `choose_sub_ge_one_sub_mul`: `1 - r * t / m ≤ C(m - r, t) / C(m, t)` for `r + t ≤ m`, `1 ≤ m`
    (repaired proof of the bound in `cor:intact` via the union bound / Pascal's identity, since the
    intermediate step `(1 - r/m)^t ≤ C(m-r, t)/C(m, t)` in `main.tex:3414` is reversed).
  - `choose_ge_div_pow`: `(m / r)^r ≤ C(m, r)` for `1 ≤ r ≤ m` (used in `cor:intact`).
  - `johnsonPerm`, `lem_intact_subscheme_of_fixer`, `lem_intact_subscheme`: induced Johnson action
    on `t`-subsets and Lemma `lem:intact-subscheme` (intact Johnson subscheme `Γ.powersetCard t`
    from `G.index < C(m, r + 1)` via the Jordan–Liebeck theorem).
- **Section 7.2 (Bipartite graphs and semiregular defect):**
  - `nbhdLeft`, `nbhdRight`, `IsSemiregular`, `IsNontrivialBipartite`, `BipTwins`, `bipAutLeft`.
  - `obs_bip_twins_iff`: in a bipartite graph, neighborhood twins, strong twins, and weak twins
    coincide.
  - `prop_semiregular_defect`: Proposition `prop:semiregular-defect` (every nontrivial semiregular
    bipartite graph has relative symmetry defect `≥ 1/2` in its left part).
-/

public section

open Equiv Equiv.Perm Finset MulAction

namespace Papers.arxiv_1512_03547

/-! ### Section 7.1: Binomial Resilience Inequalities and Intact Johnson Subschemes -/

/-- **Resilience ratio inequality (used in `cor:intact`).** For `1 ≤ m` and `r + t ≤ m`,
`1 - (r * t) / m ≤ C(m - r, t) / C(m, t)`. -/
theorem choose_sub_ge_one_sub_mul {m r t : ℕ} (hm : 1 ≤ m) (hrt : r + t ≤ m) :
    1 - ((r : ℝ) * (t : ℝ)) / (m : ℝ) ≤ ((m - r).choose t : ℝ) / (m.choose t : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (m.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hunion : m * m.choose t ≤ m * (m - r).choose t + r * t * m.choose t := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hih := ih (by omega)
      cases t with
      | zero => simp
      | succ t' =>
        have hpas : (m - r).choose (t' + 1) =
            (m - (r + 1)).choose (t' + 1) + (m - (r + 1)).choose t' := by
          have hsub : m - r = (m - (r + 1)) + 1 := by omega
          rw [hsub, Nat.choose_succ_succ, add_comm]
        have hmono : (m - (r + 1)).choose t' ≤ (m - 1).choose t' :=
          Nat.choose_le_choose t' (by omega)
        have habs : m * (m - 1).choose t' = (t' + 1) * m.choose (t' + 1) := by
          have h := Nat.add_one_mul_choose_eq (m - 1) t'
          rw [Nat.sub_add_cancel hm] at h
          linarith
        have hstep : m * (m - r).choose (t' + 1) ≤
            m * (m - (r + 1)).choose (t' + 1) + (t' + 1) * m.choose (t' + 1) := by
          rw [hpas, mul_add, ← habs]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left m hmono) _
        have hmul : (r + 1) * (t' + 1) * m.choose (t' + 1) =
            r * (t' + 1) * m.choose (t' + 1) + (t' + 1) * m.choose (t' + 1) := by ring
        omega
  have hunion_r : (m : ℝ) * (m.choose t : ℝ) ≤
      (m : ℝ) * ((m - r).choose t : ℝ) + (r : ℝ) * (t : ℝ) * (m.choose t : ℝ) := by
    exact_mod_cast hunion
  rw [le_div_iff₀ hch_pos]
  have h3 : (1 - (r : ℝ) * (t : ℝ) / (m : ℝ)) * (m : ℝ) = (m : ℝ) - (r : ℝ) * (t : ℝ) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hm_pos.ne']
  have h4 : (1 - (r : ℝ) * (t : ℝ) / (m : ℝ)) * (m.choose t : ℝ) * (m : ℝ) ≤
      ((m - r).choose t : ℝ) * (m : ℝ) := by
    calc (1 - (r : ℝ) * (t : ℝ) / (m : ℝ)) * (m.choose t : ℝ) * (m : ℝ)
        = (1 - (r : ℝ) * (t : ℝ) / (m : ℝ)) * (m : ℝ) * (m.choose t : ℝ) := by ring
      _ = ((m : ℝ) - (r : ℝ) * (t : ℝ)) * (m.choose t : ℝ) := by rw [h3]
      _ ≤ ((m - r).choose t : ℝ) * (m : ℝ) := by linarith
  exact le_of_mul_le_mul_right h4 hm_pos

/-- **Lower bound on binomial coefficients (used in `cor:intact`).** For `1 ≤ r ≤ m`,
`(m / r)^r ≤ C(m, r)`. -/
theorem choose_ge_div_pow {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ((m : ℝ) / (r : ℝ)) ^ r ≤ (m.choose r : ℝ) := by
  have hnat : m ^ r ≤ r ^ r * m.choose r := by
    have hdesc : m ^ r * r.factorial ≤ r ^ r * m.descFactorial r := by
      -- For `0 ≤ i < r`, `m * (r - i) ≤ r * (m - i)` since `r ≤ m`.
      have haux : ∀ k, k ≤ r → m ^ k * r.descFactorial k ≤ r ^ k * m.descFactorial k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
          have hstep : m * (r - k) ≤ r * (m - k) := by
            have h1 : k ≤ r := by omega
            have h2 : k ≤ m := by omega
            obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h1
            obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hrm
            have hm_eq : m = k + (a + b) := by omega
            rw [ha, hm_eq, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
            nlinarith
          calc m ^ k * m * ((r - k) * r.descFactorial k)
              = (m * (r - k)) * (m ^ k * r.descFactorial k) := by ring
            _ ≤ (r * (m - k)) * (r ^ k * m.descFactorial k) := Nat.mul_le_mul hstep (ih (by omega))
            _ = r ^ k * r * ((m - k) * m.descFactorial k) := by ring
      simpa [Nat.descFactorial_self] using haux r le_rfl
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hmul : m ^ r * r.factorial ≤ (r ^ r * m.choose r) * r.factorial := by linarith
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)]
  have hnat_r : (m : ℝ) ^ r ≤ (r : ℝ) ^ r * (m.choose r : ℝ) := by exact_mod_cast hnat
  linarith

/-- Induced permutation action of `σ : Perm (Fin m)` on `t`-subsets of `Fin m`. -/
def johnsonPerm {m : ℕ} (t : ℕ) :
    Perm (Fin m) →* Perm {S : Finset (Fin m) // S ∈ (univ : Finset (Fin m)).powersetCard t} where
  toFun σ :=
    { toFun := fun S ↦ ⟨S.val.image σ, by
        rw [mem_powersetCard]
        exact ⟨subset_univ _, by rw [card_image_of_injective _ σ.injective,
          (mem_powersetCard.mp S.prop).right]⟩⟩
      invFun := fun S ↦ ⟨S.val.image (σ⁻¹ : Perm (Fin m)), by
        rw [mem_powersetCard]
        exact ⟨subset_univ _, by rw [card_image_of_injective _ (σ⁻¹ : Perm (Fin m)).injective,
          (mem_powersetCard.mp S.prop).right]⟩⟩
      left_inv := fun S ↦ by
        ext x
        simp [mem_image]
      right_inv := fun S ↦ by
        ext x
        simp [mem_image] }
  map_one' := by
    ext S x
    simp
  map_mul' σ τ := by
    ext S x
    simp [mem_image, Perm.mul_apply]

theorem johnsonPerm_apply_val {m t : ℕ} (σ : Perm (Fin m))
    (S : {S : Finset (Fin m) // S ∈ (univ : Finset (Fin m)).powersetCard t}) :
    ((johnsonPerm t σ) S).val = S.val.image σ := by
  rfl

/-- **Lemma `lem:intact-subscheme` (structural step).** If `G ≤ Perm (Fin m)` contains the
pointwise stabilizer `Alt(m)_(T)` of a subset `T` with `|T| ≤ r`, then `Γ = Tᶜ` has size
`|Γ| ≥ m - r`, `altOn Γ ≤ G`, and the induced Johnson action `G.map (johnsonPerm t)` contains
`(altOn Γ).map (johnsonPerm t)` stabilizing the intact subscheme `Γ.powersetCard t` of size
`(|Γ| choose t) ≥ ((m - r) choose t)`. -/
theorem lem_intact_subscheme_of_fixer {m r t : ℕ} {G : Subgroup (Perm (Fin m))}
    {T : Finset (Fin m)} (hTr : #T ≤ r)
    (hfix : alternatingGroup (Fin m) ⊓ fixingSubgroup (Perm (Fin m)) (T : Set (Fin m)) ≤ G) :
    m - r ≤ #Tᶜ ∧ (m - r).choose t ≤ #(Tᶜ.powersetCard t) ∧ altOn Tᶜ ≤ G ∧
      (altOn Tᶜ).map (johnsonPerm t) ≤ G.map (johnsonPerm t) := by
  have hTc : m - r ≤ #Tᶜ := by
    have h1 := card_compl T
    rw [Fintype.card_fin] at h1
    omega
  have halt : altOn Tᶜ ≤ G := by
    rw [altOn_le_iff]
    intro a ha b hb c hc hab hac hbc
    apply hfix
    refine Subgroup.mem_inf.mpr ⟨(isThreeCycle_cyc3 hab hac hbc).mem_alternatingGroup, ?_⟩
    rw [mem_fixingSubgroup_iff]
    intro x hx
    have hxa : x ≠ a := fun h ↦ (mem_compl.mp ha) (h ▸ hx)
    have hxb : x ≠ b := fun h ↦ (mem_compl.mp hb) (h ▸ hx)
    have hxc : x ≠ c := fun h ↦ (mem_compl.mp hc) (h ▸ hx)
    exact cyc3_apply_of_ne hxa hxb hxc
  exact ⟨hTc, by rw [card_powersetCard]; exact Nat.choose_le_choose t hTc, halt,
    Subgroup.map_mono halt⟩

/-- **Lemma `lem:intact-subscheme` (Intact Johnson subscheme).** Let `G ≤ Sym(Fin m)` with
`9 ≤ m` and `4 * (r + 1) ≤ m`. If `G.index < m.choose (r + 1)`, then there exists a subset
`Γ ⊆ Fin m` of size `m - r ≤ #Γ` such that `altOn Γ ≤ G` and
`(altOn Γ).map (johnsonPerm t) ≤ G.map (johnsonPerm t)` on the intact Johnson subscheme
`Γ.powersetCard t` of size `≥ (m - r).choose t`. -/
theorem lem_intact_subscheme (hJL : JordanLiebeckHyp) {m r t : ℕ} (hm : 9 ≤ m)
    (hrm : 4 * (r + 1) ≤ m)
    {G : Subgroup (Perm (Fin m))} (hidx : G.index < m.choose (r + 1)) :
    ∃ Γ : Finset (Fin m),
      m - r ≤ #Γ ∧ (m - r).choose t ≤ #(Γ.powersetCard t) ∧ altOn Γ ≤ G ∧
        (altOn Γ).map (johnsonPerm t) ≤ G.map (johnsonPerm t) := by
  obtain ⟨T, hTlt, hTfix, _⟩ := jordanLiebeck_smallIndex_sym hJL hm (Nat.succ_pos r) hrm G hidx
  exact ⟨Tᶜ, lem_intact_subscheme_of_fixer (Nat.lt_succ_iff.mp hTlt) hTfix⟩

/-- **Corollary `cor:intact` (Large intact Johnson subscheme).** Let `G ≤ Sym(Fin m)` with `9 ≤ m`,
`1 ≤ t`, `0 < ε`, and `r : ℕ` satisfying `(r : ℝ) * t ≤ ε * m`, `4 * (r + 1) ≤ m`, and
`r + t ≤ m`. If `G.index < m.choose (r + 1)` (in particular, if
`(G.index : ℝ) < (m / (r + 1)) ^ (r + 1)` via `choose_ge_div_pow`), then `G` contains `altOn Γ`
and `G.map (johnsonPerm t)` contains `(altOn Γ).map (johnsonPerm t)` for a subset `Γ ⊆ Fin m`
whose `t`-subsets have relative size at least `1 - ε`. -/
theorem cor_intact (hJL : JordanLiebeckHyp) {m r t : ℕ} {ε : ℝ} (hm : 9 ≤ m)
    (hrε : (r : ℝ) * (t : ℝ) ≤ ε * (m : ℝ))
    (hrm : 4 * (r + 1) ≤ m) (hrt : r + t ≤ m)
    {G : Subgroup (Perm (Fin m))} (hidx : G.index < m.choose (r + 1)) :
    ∃ Γ : Finset (Fin m),
      altOn Γ ≤ G ∧
      (altOn Γ).map (johnsonPerm t) ≤ G.map (johnsonPerm t) ∧
      1 - ε ≤ (#(Γ.powersetCard t) : ℝ) / (m.choose t : ℝ) := by
  obtain ⟨Γ, _, hpow, halt, hjohnson⟩ := lem_intact_subscheme hJL (t := t) hm hrm hidx
  refine ⟨Γ, halt, hjohnson, ?_⟩
  have h1 : 1 - (r : ℝ) * (t : ℝ) / (m : ℝ) ≤ ((m - r).choose t : ℝ) / (m.choose t : ℝ) :=
    choose_sub_ge_one_sub_mul (by omega) hrt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_le : (r : ℝ) * (t : ℝ) / (m : ℝ) ≤ ε := (div_le_iff₀ hm_pos).mpr hrε
  have hcho_pos : (0 : ℝ) < (m.choose t : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2 : ((m - r).choose t : ℝ) / (m.choose t : ℝ) ≤
      (#(Γ.powersetCard t) : ℝ) / (m.choose t : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hpow) (le_of_lt hcho_pos)
  linarith

/-! ### Section 7.2: Bipartite Graphs and Semiregular Symmetry Defect -/

section Bipartite

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (E : V₁ → V₂ → Prop) [DecidableRel E]

/-- Neighborhood of a left vertex `x ∈ V₁` in the bipartite graph `(V₁, V₂; E)`. -/
@[expose] def nbhdLeft (x : V₁) : Finset V₂ := univ.filter fun y ↦ E x y

/-- Neighborhood of a right vertex `y ∈ V₂` in the bipartite graph `(V₁, V₂; E)`. -/
@[expose] def nbhdRight (y : V₂) : Finset V₁ := univ.filter fun x ↦ E x y

/-- A bipartite graph `(V₁, V₂; E)` is *semiregular* if all vertices in `V₁` have the same degree
and all vertices in `V₂` have the same degree. -/
def IsSemiregular : Prop :=
  ∃ d₁ d₂ : ℕ, (∀ x : V₁, #(nbhdLeft E x) = d₁) ∧ ∀ y : V₂, #(nbhdRight E y) = d₂

/-- A bipartite graph is *nontrivial* if it is neither empty nor complete. -/
def IsNontrivialBipartite : Prop := (∃ x y, E x y) ∧ (∃ x y, ¬E x y)

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem isSemiregular_iff :
    IsSemiregular E ↔
      ∃ d₁ d₂ : ℕ, (∀ x : V₁, #(nbhdLeft E x) = d₁) ∧ ∀ y : V₂, #(nbhdRight E y) = d₂ := Iff.rfl

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableRel E] in
theorem isNontrivialBipartite_iff :
    IsNontrivialBipartite E ↔ (∃ x y, E x y) ∧ (∃ x y, ¬E x y) := Iff.rfl

/-- Distinct vertices `x₁, x₂ ∈ V₁` are *bipartite twins* if they have the same neighborhood. -/
def BipTwins (x₁ x₂ : V₁) : Prop := x₁ ≠ x₂ ∧ ∀ y : V₂, E x₁ y ↔ E x₂ y

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableRel E] in
theorem bipTwins_iff {x₁ x₂ : V₁} : BipTwins E x₁ x₂ ↔ x₁ ≠ x₂ ∧ ∀ y : V₂, E x₁ y ↔ E x₂ y :=
  Iff.rfl

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableRel E] in
/-- Left-part automorphisms of `(V₁, V₂; E)` fixing `V₂` pointwise (or equivalently permutations of
`V₁` that extend to an automorphism of `(V₁, V₂; E)` fixing `V₂` pointwise). -/
def bipAutLeft : Subgroup (Perm V₁) where
  carrier := {σ | ∀ x y, E (σ x) y ↔ E x y}
  one_mem' _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ x y := by
    simp only [Set.mem_ofPred_eq] at hσ hτ
    rw [Perm.mul_apply, hσ, hτ]
  inv_mem' {σ} hσ x y := by
    simp only [Set.mem_ofPred_eq] at hσ
    simpa using (hσ (σ⁻¹ x) y).symm

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableRel E] in
theorem mem_bipAutLeft {σ : Perm V₁} : σ ∈ bipAutLeft E ↔ ∀ x y, E (σ x) y ↔ E x y := Iff.rfl

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₂] [DecidableRel E] in
/-- **Observation (Section 7.2).** In a bipartite graph, neighborhood twins, strong twins, and
weak twins for `bipAutLeft E` coincide. -/
theorem obs_bip_twins_iff {x₁ x₂ : V₁} :
    BipTwins E x₁ x₂ ↔ StrongTwins (bipAutLeft E) x₁ x₂ ∧ WeakTwins (bipAutLeft E) x₁ x₂ := by
  have h1 : BipTwins E x₁ x₂ ↔ StrongTwins (bipAutLeft E) x₁ x₂ := by
    rw [BipTwins, strongTwins_iff, mem_bipAutLeft]
    refine and_congr_right fun hne ↦ ⟨fun h x y ↦ ?_, fun h y ↦ ?_⟩
    · rw [swap_apply_def]
      split_ifs with hx1 hx2
      · subst hx1; exact (h y).symm
      · subst hx2; exact h y
      · rfl
    · have := h x₁ y
      rw [swap_apply_left] at this
      exact this.symm
  have h2 : StrongTwins (bipAutLeft E) x₁ x₂ ↔ WeakTwins (bipAutLeft E) x₁ x₂ := by
    refine ⟨StrongTwins.weakTwins, fun hW ↦ ?_⟩
    obtain ⟨hne, hs | ⟨z, hzx₁, hzx₂, hz⟩⟩ := weakTwins_iff.mp hW
    · exact strongTwins_iff.mpr ⟨hne, hs⟩
    · rw [← h1]
      refine ⟨hne, fun y ↦ ?_⟩
      have := (mem_bipAutLeft E).mp hz x₁ y
      rw [cyc3_apply_left hne hzx₁.symm] at this
      exact this.symm
  exact ⟨fun h ↦ ⟨h1.mp h, h2.mp (h1.mp h)⟩, fun ⟨hS, _⟩ ↦ h1.mpr hS⟩

omit [DecidableEq V₂] in
/-- **Proposition `prop:semiregular-defect` (Semiregular defect).** Let `X = (V₁, V₂; E)` be a
nontrivial semiregular bipartite graph. Then every defect set `T ⊆ V₁` (so `Tᶜ` is weakly
symmetrical for `bipAutLeft E`) satisfies `|V₁| ≤ 2 |T|`, i.e., the relative symmetry defect of
`V₁` is at least `1/2`. -/
theorem prop_semiregular_defect (hsemi : IsSemiregular E) (hnt : IsNontrivialBipartite E)
    {T : Finset V₁} (hT : IsDefectSet (bipAutLeft E) T) :
    Fintype.card V₁ ≤ 2 * #T := by
  obtain ⟨d₁, d₂, hd₁, hd₂⟩ := hsemi
  obtain ⟨⟨x₀, y₀, hE₀⟩, ⟨x₁, y₁, hnE₁⟩⟩ := hnt
  have hW : WeaklySymmetrical (bipAutLeft E) Tᶜ := (isDefectSet_def T).mp hT
  obtain ⟨hTc2, hWpair⟩ := (weaklySymmetrical_def Tᶜ).mp hW
  have htwins : ∀ a ∈ Tᶜ, ∀ b ∈ Tᶜ, ∀ y : V₂, E a y ↔ E b y := by
    intro a ha b hb y
    by_cases hab : a = b
    · rw [hab]
    · obtain ⟨hne, hs | ⟨z, hza, -, hz⟩⟩ := weakTwins_iff.mp (hWpair a ha b hb hab)
      · have h := (mem_bipAutLeft E).mp hs a y
        rw [swap_apply_left] at h
        exact h.symm
      · have h := (mem_bipAutLeft E).mp hz a y
        rw [cyc3_apply_left hne hza.symm] at h
        exact h.symm
  have hd₁_pos : 0 < d₁ := by
    rw [← hd₁ x₀, nbhdLeft]
    exact card_pos.mpr ⟨y₀, by simp [hE₀]⟩
  have hd₁_lt : d₁ < Fintype.card V₂ := by
    rw [← hd₁ x₁, nbhdLeft]
    have hss : (univ.filter fun y : V₂ ↦ E x₁ y) ⊂ univ := by
      rw [ssubset_iff_of_subset (subset_univ _)]
      exact ⟨y₁, mem_univ y₁, by simp [hnE₁]⟩
    simpa [card_univ] using card_lt_card hss
  obtain ⟨a₀, ha₀⟩ : Tᶜ.Nonempty := card_pos.mp (by omega)
  have hTc_le : 2 * #Tᶜ ≤ Fintype.card V₁ := by
    by_cases hd₂_half : 2 * d₂ ≤ Fintype.card V₁
    · obtain ⟨y, hy⟩ : (nbhdLeft E a₀).Nonempty := card_pos.mp (by rw [hd₁ a₀]; exact hd₁_pos)
      have ha₀y : E a₀ y := (mem_filter.mp hy).right
      have hsub : Tᶜ ⊆ nbhdRight E y := by
        intro a ha
        exact mem_filter.mpr ⟨mem_univ a, (htwins a₀ ha₀ a ha y).mp ha₀y⟩
      have hle : #Tᶜ ≤ d₂ := (card_le_card hsub).trans (hd₂ y).le
      omega
    · have hcompl_pos : 0 < #(univ.filter fun y : V₂ ↦ ¬E a₀ y) := by
        have h := card_filter_add_card_filter_not (s := (univ : Finset V₂)) (fun y ↦ E a₀ y)
        have h1 : #(univ.filter fun y : V₂ ↦ E a₀ y) = d₁ := hd₁ a₀
        rw [card_univ] at h
        omega
      obtain ⟨y, hy⟩ := card_pos.mp hcompl_pos
      have ha₀y : ¬E a₀ y := (mem_filter.mp hy).right
      have hsub : Tᶜ ⊆ univ.filter fun x : V₁ ↦ ¬E x y := by
        intro a ha
        exact mem_filter.mpr ⟨mem_univ a, fun hEa ↦ ha₀y ((htwins a₀ ha₀ a ha y).mpr hEa)⟩
      have hcompl_card : #(univ.filter fun x : V₁ ↦ ¬E x y) = Fintype.card V₁ - d₂ := by
        have h := card_filter_add_card_filter_not (s := (univ : Finset V₁)) (fun x ↦ E x y)
        have h2 : #(univ.filter fun x : V₁ ↦ E x y) = d₂ := hd₂ y
        rw [card_univ] at h
        omega
      have hle : #Tᶜ ≤ Fintype.card V₁ - d₂ := (card_le_card hsub).trans hcompl_card.le
      omega
  have hTc_eq := card_compl T
  have hTle := card_le_univ T
  omega

end Bipartite

end Papers.arxiv_1512_03547
