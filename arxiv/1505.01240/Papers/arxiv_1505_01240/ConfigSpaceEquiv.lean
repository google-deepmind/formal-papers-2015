module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wensheng Cao, "Congruence classes of points
   in quaternionic hyperbolic spaces", arXiv:1505.01240 (v2), https://arxiv.org/abs/1505.01240,
   DOI: https://doi.org/10.1007/s10711-015-0099-z. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.GroupTheory.GroupAction.Defs
public import Papers.arxiv_1505_01240.QuadrupleModuli
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity

/-!
# Boundary Quadruple Configuration Space and Global Sharp Moduli Bijection

Configuration space `ConfigSpace n` of pairwise distinct boundary quadruples modulo `PSp n`, the
canonical sharp moduli map `configTauSharp`, global realization map `moduliToConfig`, bijection
`configTauSharpEquiv`, and global continuity of `moduliToConfig` across all strata of
`rawModuliSet n` for Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic spaces*
(`arXiv:1505.01240v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_1505_01240.DistinctBoundaryQuadruple`, `ConfigSpace`, `configTauSharp`,
  `coe_configTauSharp_mk`, `moduliToConfig`, `moduliToConfig_def`,
  `exists_polarQuadruple_of_rawModuliSet`, `moduliToConfig_configTauSharp`,
  `configTauSharp_moduliToConfig`, `configTauSharpEquiv`, `continuous_moduliToConfig`:
  configuration space quotient, continuous parametrization from `rawModuliSet n`, and global
  bijection onto `sharpModuliSet n`.

## Source correspondence

* `\label{dfntau}`, `\label{thm-moduli}`: `DistinctBoundaryQuadruple`, `ConfigSpace`,
  `configTauSharp`, `moduliToConfig`, `continuous_moduliToConfig`, `configTauSharpEquiv`.
-/

public section

open Filter Matrix QuaternionicHyperbolic Real Set Topology
open scoped Matrix Quaternion

namespace Papers.arxiv_1505_01240

local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "HQuad[" m "]" => Fin 4 → Fin (m + 1) → ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "mGM" => modelGramMatrix

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨_ + 4, h⟩ => absurd h (by omega)

private lemma fin_cases_zlm {n : ℕ} {P : Fin (n + 1) → Prop} (h0 : P 0) (hl : P (Fin.last n))
    (hm : ∀ k : Fin (n - 1), P (midIdx k)) (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0; · exact hi0 ▸ h0
  by_cases hil : i = Fin.last n; · exact hil ▸ hl
  have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  have hl' : i.1 ≠ n := fun h ↦ hil (Fin.ext (by simp [h]))
  exact (Fin.ext (by simp [val_midIdx]; omega) : i = midIdx ⟨i.1 - 1, by omega⟩) ▸ hm _

private lemma fzl {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

private lemma flz {n : ℕ} (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) := (fzl hn).symm

private lemma isLift_mkBoundary_coe {n : ℕ} (z : HVec[n]) (hz : IsNull z) :
    IsLift (cB (mkBoundary z hz)) z := isLift_iff.mpr ⟨hz.ne_zero, by simp⟩

private lemma polar_two_zero {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ]) :
    polarNormQuadruple κ₁ κ₂ A α β 2 0 = -expIQuat (-A) := by
  simp [polarNormQuadruple_def]

private lemma polar_two_last {n : ℕ} (hn : 1 ≤ n) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ)
    (α β : Fin (n - 1) → ℍ[ℝ]) : polarNormQuadruple κ₁ κ₂ A α β 2 (Fin.last n) = 1 := by
  simp [polarNormQuadruple_def, flz hn]

private lemma polar_two_mid {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ])
    (k : Fin (n - 1)) : polarNormQuadruple κ₁ κ₂ A α β 2 (midIdx k) = α k := by
  have hk : k.1 + 1 < n := by omega
  simp [polarNormQuadruple_def, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]

private lemma polar_three_zero {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ]) :
    polarNormQuadruple κ₁ κ₂ A α β 3 0 = star κ₁ := by
  simp [polarNormQuadruple_def]

private lemma polar_three_last {n : ℕ} (hn : 1 ≤ n) (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ)
    (α β : Fin (n - 1) → ℍ[ℝ]) : polarNormQuadruple κ₁ κ₂ A α β 3 (Fin.last n) = star κ₂ := by
  simp [polarNormQuadruple_def, flz hn]

private lemma polar_three_mid {n : ℕ} (κ₁ κ₂ : ℍ[ℝ]) (A : ℝ) (α β : Fin (n - 1) → ℍ[ℝ])
    (k : Fin (n - 1)) : polarNormQuadruple κ₁ κ₂ A α β 3 (midIdx k) = β k := by
  have hk : k.1 + 1 < n := by omega
  simp [polarNormQuadruple_def, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]

/-- Space of quadruples of pairwise distinct ideal boundary points in `Boundary n`, equipped with
the subspace topology from `Fin 4 → Boundary n`. -/
abbrev DistinctBoundaryQuadruple (n : ℕ) : Type :=
  { p : Fin 4 → Boundary n // Pairwise fun i j ↦ p i ≠ p j }

/-- Diagonal action of `PSp n` on `DistinctBoundaryQuadruple n`. -/
noncomputable scoped instance instMulActionDistinctBoundaryQuadruple (n : ℕ) :
    MulAction (PSp n) (DistinctBoundaryQuadruple n) where
  smul g p := ⟨fun i ↦ g • p.1 i, fun _ _ hij h ↦ p.2 hij (MulAction.injective g h)⟩
  one_smul p := Subtype.ext (funext fun i ↦ one_smul (PSp n) (p.1 i))
  mul_smul g₁ g₂ p := Subtype.ext (funext fun i ↦ mul_smul g₁ g₂ (p.1 i))

/-- Joint continuity of the diagonal `PSp n` action on `DistinctBoundaryQuadruple n`. -/
scoped instance instContinuousSMulDistinctBoundaryQuadruple (n : ℕ) :
    ContinuousSMul (PSp n) (DistinctBoundaryQuadruple n) where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_smul.comp
      (continuous_fst.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd)))

/-- Configuration space `𝓜(n)` of pairwise distinct boundary quadruples modulo the diagonal action
of `PSp n`, equipped with the quotient topology. -/
abbrev ConfigSpace (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (PSp n) (DistinctBoundaryQuadruple n)

/-- Canonical sharp moduli map `τ♯ : ConfigSpace n → sharpModuliSet n` (`2 ≤ n`). -/
noncomputable def configTauSharp {n : ℕ} (hn : 2 ≤ n) : ConfigSpace n → sharpModuliSet n :=
  Quotient.lift
    (fun p : DistinctBoundaryQuadruple n ↦
      ⟨tauSharp (by omega) p.1 p.2, tauSharp_mem_sharpModuliSet hn p.1 p.2⟩)
    fun p q hpq ↦ Subtype.ext <| by
      obtain ⟨g, hg⟩ := hpq
      exact ((quadruple_congruent_psp_iff_tauSharp_eq (by omega) q.2 p.2).mp
        ⟨g, fun i ↦ congrFun (congrArg Subtype.val hg) i⟩).symm

/-- Evaluation of `configTauSharp` on an orbit representative `p : DistinctBoundaryQuadruple n`. -/
theorem coe_configTauSharp_mk {n : ℕ} (hn : 2 ≤ n) (p : DistinctBoundaryQuadruple n) :
    (configTauSharp hn ⟦p⟧ : ℂ × ℂ × ℂ × ℝ × ℝ) = tauSharp (by omega) p.1 p.2 := by
  rfl

private noncomputable def polarDistinctQuadruple {n : ℕ} (hn : 1 ≤ n) {κ₁ κ₂ : ℍ[ℝ]} {A : ℝ}
    (α β : Fin (n - 1) → ℍ[ℝ]) (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hαβ : star β ⬝ᵥ α = 1 + κ₂ * expIQuat (-A) - κ₁)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos A)
    (hβ : ∑ k, ‖β k‖ ^ 2 = -2 * (κ₁ * star κ₂).re) : DistinctBoundaryQuadruple n :=
  let hN := isNull_polarNormQuadruple hn hκ₁ hαβ hα hβ
  ⟨fun i ↦ mkBoundary (polarNormQuadruple κ₁ κ₂ A α β i) (hN i),
    pairwise_mkBoundary_polarNormQuadruple_ne hn hκ₁ hκ₂ hαβ hα hβ⟩

private lemma quatModuliCond_of_rawModuliSet {n : ℕ} (q : rawModuliSet n) :
    quatModuliCond n (κ₁OfCoord q.1.1 q.1.2.2.2.1) (κOfComplex q.1.2.1 q.1.2.2.1)
      q.1.2.2.2.2 := by
  rcases q with ⟨⟨c₁, c₂, c₃, t, A⟩, hq⟩
  exact ((mem_rawModuliSet_iff_quatModuliCond n c₁ c₂ c₃ t A).mp hq).2

/-- Realization map sending any parameter tuple `q ∈ rawModuliSet n` (`2 ≤ n`) to its congruence
class in `ConfigSpace n` via `polarNormQuadruple`. -/
noncomputable def moduliToConfig {n : ℕ} (hn : 2 ≤ n) (q : rawModuliSet n) : ConfigSpace n :=
  let hmod := ((mem_rawModuliSet_iff_quatModuliCond n q.1.1 q.1.2.1 q.1.2.2.1
    q.1.2.2.2.1 q.1.2.2.2.2).mp q.2).2
  let hsol := exists_alpha_beta_of_quatModuliCond hn hmod
  let hm := (quatModuliCond_def n _ _ _).mp hmod
  let hN := isNull_polarNormQuadruple (by omega) hm.2.2.2.1
    hsol.choose_spec.choose_spec.1 hsol.choose_spec.choose_spec.2.1
    hsol.choose_spec.choose_spec.2.2
  ⟦⟨fun i ↦ mkBoundary (polarNormQuadruple _ _ _ hsol.choose hsol.choose_spec.choose i) (hN i),
    pairwise_mkBoundary_polarNormQuadruple_ne (by omega) hm.2.2.2.1 hm.2.2.2.2.1
      hsol.choose_spec.choose_spec.1 hsol.choose_spec.choose_spec.2.1
      hsol.choose_spec.choose_spec.2.2⟩⟧

/-- Defining formula for `moduliToConfig`. -/
theorem moduliToConfig_def {n : ℕ} (hn : 2 ≤ n) (q : rawModuliSet n) :
    moduliToConfig hn q =
      let hmod := ((mem_rawModuliSet_iff_quatModuliCond n q.1.1 q.1.2.1 q.1.2.2.1
        q.1.2.2.2.1 q.1.2.2.2.2).mp q.2).2
      let hsol := exists_alpha_beta_of_quatModuliCond hn hmod
      let hm := (quatModuliCond_def n _ _ _).mp hmod
      let hN := isNull_polarNormQuadruple (by omega) hm.2.2.2.1
        hsol.choose_spec.choose_spec.1 hsol.choose_spec.choose_spec.2.1
        hsol.choose_spec.choose_spec.2.2
      ⟦⟨fun i ↦ mkBoundary (polarNormQuadruple _ _ _ hsol.choose hsol.choose_spec.choose i) (hN i),
        pairwise_mkBoundary_polarNormQuadruple_ne (by omega) hm.2.2.2.1 hm.2.2.2.2.1
          hsol.choose_spec.choose_spec.1 hsol.choose_spec.choose_spec.2.1
          hsol.choose_spec.choose_spec.2.2⟩⟧ := by
  rfl

/-- Realizing a parameter tuple `q ∈ rawModuliSet n` by a polar boundary quadruple lift. -/
theorem exists_polarQuadruple_of_rawModuliSet {n : ℕ} (hn : 2 ≤ n) (q : rawModuliSet n) :
    ∃ (P : DistinctBoundaryQuadruple n) (nVec : HQuad[n]),
      (∀ i, IsLift (cB (P.1 i)) (nVec i)) ∧
      gramMatrix nVec = mGM (κ₁OfCoord q.1.1 q.1.2.2.2.1)
        (κOfComplex q.1.2.1 q.1.2.2.1) q.1.2.2.2.2 ∧
      (⟦P⟧ : ConfigSpace n) = moduliToConfig hn q := by
  have hn1 : 1 ≤ n := by omega
  let hmod := quatModuliCond_of_rawModuliSet q
  let hsol := exists_alpha_beta_of_quatModuliCond hn hmod
  let hm := (quatModuliCond_def n _ _ _).mp hmod
  refine ⟨polarDistinctQuadruple hn1 hsol.choose hsol.choose_spec.choose
      hm.2.2.2.1 hm.2.2.2.2.1 hsol.choose_spec.choose_spec.1
      hsol.choose_spec.choose_spec.2.1 hsol.choose_spec.choose_spec.2.2,
    polarNormQuadruple _ _ _ hsol.choose hsol.choose_spec.choose,
    fun i ↦ isLift_mkBoundary_coe _ _,
    gramMatrix_polarNormQuadruple hn1 hsol.choose_spec.choose_spec.1
      hsol.choose_spec.choose_spec.2.1 hsol.choose_spec.choose_spec.2.2, ?_⟩
  rcases q with ⟨⟨c₁, c₂, c₃, t, A⟩, hq⟩
  rfl

private lemma quot_mk_polarDistinctQuadruple_eq_moduliToConfig {n : ℕ} (hn : 2 ≤ n)
    (q : rawModuliSet n) {α β : Fin (n - 1) → ℍ[ℝ]}
    (hκ₁ : κ₁OfCoord q.1.1 q.1.2.2.2.1 ≠ 0) (hκ₂ : κOfComplex q.1.2.1 q.1.2.2.1 ≠ 0)
    (hαβ : star β ⬝ᵥ α =
      1 + κOfComplex q.1.2.1 q.1.2.2.1 * expIQuat (-q.1.2.2.2.2) -
        κ₁OfCoord q.1.1 q.1.2.2.2.1)
    (hα : ∑ k, ‖α k‖ ^ 2 = 2 * Real.cos q.1.2.2.2.2)
    (hβ : ∑ k, ‖β k‖ ^ 2 =
      -2 * (κ₁OfCoord q.1.1 q.1.2.2.2.1 * star (κOfComplex q.1.2.1 q.1.2.2.1)).re) :
    (⟦polarDistinctQuadruple (by omega) α β hκ₁ hκ₂ hαβ hα hβ⟧ : ConfigSpace n) =
      moduliToConfig hn q := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨P, nVec, hLP, hGP, hP_eq⟩ := exists_polarQuadruple_of_rawModuliSet hn q
  set P₁ := polarDistinctQuadruple hn1 α β hκ₁ hκ₂ hαβ hα hβ
  have hG₁ := gramMatrix_polarNormQuadruple hn1 hαβ hα hβ
  have hL₁ : ∀ i, IsLift (cB (P₁.1 i)) (polarNormQuadruple _ _ _ α β i) :=
    fun i ↦ isLift_mkBoundary_coe _ _
  obtain ⟨g, hg⟩ := (quadruple_congruent_psp_iff_isGramEquiv hn1 P.2 P₁.2 hLP hL₁).mpr
    (hGP.trans hG₁.symm ▸ isGramEquiv_refl _)
  rw [← hP_eq]
  exact Quotient.sound ⟨g, Subtype.ext (funext hg)⟩

/-- Left inverse identity `moduliToConfig ∘ configTauSharp = id` (`2 ≤ n`). -/
theorem moduliToConfig_configTauSharp {n : ℕ} (hn : 2 ≤ n) (x : ConfigSpace n) :
    moduliToConfig hn ⟨(configTauSharp hn x).1,
      sharpModuliSet_subset_rawModuliSet n (configTauSharp hn x).2⟩ = x := by
  have hn1 : 1 ≤ n := by omega
  induction x using Quotient.inductionOn with
  | h p =>
    set q : rawModuliSet n := ⟨tauSharp hn1 p.1 p.2, tauSharp_mem_rawModuliSet hn p.1 p.2⟩
    change moduliToConfig hn q = ⟦p⟧
    obtain ⟨P, nVecP, hLP, hGP, hP_eq⟩ := exists_polarQuadruple_of_rawModuliSet hn q
    obtain ⟨nVec, hnLift, hnG⟩ := exists_isLift_gramMatrix_eq_normalizedGramMatrix hn1 p.1 p.2
    rw [normalizedGramMatrix_def] at hnG
    obtain ⟨g, hg⟩ := (quadruple_congruent_psp_iff_isGramEquiv hn1 p.2 P.2 hnLift hLP).mpr
      (hnG.trans hGP.symm ▸ isGramEquiv_refl _)
    rw [← hP_eq]
    exact Quotient.sound ⟨g, Subtype.ext (funext hg)⟩

/-- Right inverse identity `configTauSharp ∘ moduliToConfig = id` on `sharpModuliSet n`
(`2 ≤ n`). -/
theorem configTauSharp_moduliToConfig {n : ℕ} (hn : 2 ≤ n) (q : sharpModuliSet n) :
    configTauSharp hn (moduliToConfig hn ⟨q.1, sharpModuliSet_subset_rawModuliSet n q.2⟩) = q := by
  have hn1 : 1 ≤ n := by omega
  rcases q with ⟨⟨c₁, c₂, c₃, t, A⟩, hsharp⟩
  obtain ⟨hraw, hs⟩ := (mem_sharpModuliSet_iff n c₁ c₂ c₃ t A).mp hsharp
  obtain ⟨ht, hmod⟩ := (mem_rawModuliSet_iff_quatModuliCond n c₁ c₂ c₃ t A).mp hraw
  have hA := ((quatModuliCond_def n _ _ _).mp hmod).1
  set qr : rawModuliSet n := ⟨(c₁, c₂, c₃, t, A), hraw⟩
  obtain ⟨P, nVec, hLP, hGP, hP_eq⟩ := exists_polarQuadruple_of_rawModuliSet hn qr
  rw [← hP_eq]
  apply Subtype.ext
  change tauSharp hn1 P.1 P.2 = (c₁, c₂, c₃, t, A)
  exact (eq_tauSharp_of_sharpModuliCond hn1 P.2 hLP hA ht hs (hGP ▸ isGramEquiv_refl _)).symm

/-- Global bijection between `ConfigSpace n` and the sharp transversal moduli space
`sharpModuliSet n` (`2 ≤ n`). -/
noncomputable def configTauSharpEquiv {n : ℕ} (hn : 2 ≤ n) :
    ConfigSpace n ≃ sharpModuliSet n where
  toFun := configTauSharp hn
  invFun q := moduliToConfig hn ⟨q.1, sharpModuliSet_subset_rawModuliSet n q.2⟩
  left_inv := moduliToConfig_configTauSharp hn
  right_inv := configTauSharp_moduliToConfig hn

/-- Forward evaluation of `configTauSharpEquiv`. -/
@[simp]
theorem configTauSharpEquiv_apply {n : ℕ} (hn : 2 ≤ n) (x : ConfigSpace n) :
    configTauSharpEquiv hn x = configTauSharp hn x := by
  rfl

/-- Inverse evaluation of `configTauSharpEquiv`. -/
@[simp]
theorem configTauSharpEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) (q : sharpModuliSet n) :
    (configTauSharpEquiv hn).symm q =
      moduliToConfig hn ⟨q.1, sharpModuliSet_subset_rawModuliSet n q.2⟩ := by
  rfl

private lemma continuousAt_quot_mk_of_polar {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hn : 1 ≤ n) {x₀ : X} {fκ₁ fκ₂ : X → ℍ[ℝ]} {fA : X → ℝ}
    {fα fβ : X → Fin (n - 1) → ℍ[ℝ]}
    (hκ₁_c : ContinuousAt fκ₁ x₀) (hκ₂_c : ContinuousAt fκ₂ x₀) (hA_c : ContinuousAt fA x₀)
    (hα_c : ContinuousAt fα x₀) (hβ_c : ContinuousAt fβ x₀)
    (hκ₁ : ∀ x, fκ₁ x ≠ 0) (hκ₂ : ∀ x, fκ₂ x ≠ 0)
    (hαβ : ∀ x, star (fβ x) ⬝ᵥ fα x = 1 + fκ₂ x * expIQuat (-fA x) - fκ₁ x)
    (hα : ∀ x, ∑ k, ‖fα x k‖ ^ 2 = 2 * Real.cos (fA x))
    (hβ : ∀ x, ∑ k, ‖fβ x k‖ ^ 2 = -2 * (fκ₁ x * star (fκ₂ x)).re) :
    ContinuousAt (fun x ↦
      (⟦polarDistinctQuadruple hn (fα x) (fβ x) (hκ₁ x) (hκ₂ x) (hαβ x) (hα x) (hβ x)⟧ :
        ConfigSpace n)) x₀ := by
  have hv_c : ∀ i : Fin 4,
      ContinuousAt (fun x ↦ polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) i) x₀ := by
    refine fin4_cases ?_ ?_ ?_ ?_
    · refine continuousAt_pi.mpr fun j ↦ ?_
      have h0 : (fun x ↦ polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) 0 j) =
          fun _ ↦ originLift n j := funext fun _ ↦ by rw [polarNormQuadruple_def]; rfl
      rw [h0]; exact continuousAt_const
    · refine continuousAt_pi.mpr fun j ↦ ?_
      have h1 : (fun x ↦ polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) 1 j) =
          fun _ ↦ (Pi.single 0 (1 : ℍ[ℝ]) : HVec[n]) j :=
        funext fun _ ↦ by rw [polarNormQuadruple_def]; rfl
      rw [h1]; exact continuousAt_const
    · refine continuousAt_pi.mpr (fin_cases_zlm ?_ ?_ fun k ↦ ?_)
      · simp only [polar_two_zero]
        exact (continuous_expIQuat.continuousAt.comp hA_c.neg).neg
      · simp only [polar_two_last hn]; exact continuousAt_const
      · simp only [polar_two_mid]; exact (continuous_apply k).continuousAt.comp hα_c
    · refine continuousAt_pi.mpr (fin_cases_zlm ?_ ?_ fun k ↦ ?_)
      · simp only [polar_three_zero]; exact hκ₁_c.star
      · simp only [polar_three_last hn]; exact hκ₂_c.star
      · simp only [polar_three_mid]; exact (continuous_apply k).continuousAt.comp hβ_c
  have hb_c : ∀ i : Fin 4, ContinuousAt (fun x ↦
      mkBoundary (polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) i)
        (isNull_polarNormQuadruple hn (hκ₁ x) (hαβ x) (hα x) (hβ x) i)) x₀ := fun i ↦ by
    have hsub : ContinuousAt (fun x ↦
        (⟨polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) i,
          (isNull_polarNormQuadruple hn (hκ₁ x) (hαβ x) (hα x) (hβ x) i).ne_zero⟩ :
          { z : HVec[n] // z ≠ 0 })) x₀ := by
      have hind : Topology.IsInducing
          (Subtype.val : { z : HVec[n] // z ≠ 0 } → HVec[n]) := .mk rfl
      exact hind.continuousAt_iff.mpr (hv_c i)
    have hval : ContinuousAt (fun x ↦
        (mkBoundary (polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) i)
          (isNull_polarNormQuadruple hn (hκ₁ x) (hαβ x) (hα x) (hβ x) i)).val) x₀ := by
      have hproj_eq : (fun x ↦
          (mkBoundary (polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) i)
            (isNull_polarNormQuadruple hn (hκ₁ x) (hαβ x) (hα x) (hβ x) i)).val) =
          (fun z : { z : HVec[n] // z ≠ 0 } ↦ project z.1 z.2) ∘ fun x ↦
            ⟨polarNormQuadruple (fκ₁ x) (fκ₂ x) (fA x) (fα x) (fβ x) i,
              (isNull_polarNormQuadruple hn (hκ₁ x) (hαβ x) (hα x) (hβ x) i).ne_zero⟩ :=
        funext fun x ↦ val_mkBoundary _ _
      rw [hproj_eq]
      exact (continuous_project n).continuousAt.comp hsub
    exact (IsInducing.mk (f := @Boundary.val n) rfl).continuousAt_iff.mpr hval
  have hquad_c : ContinuousAt (fun x ↦
      polarDistinctQuadruple hn (fα x) (fβ x) (hκ₁ x) (hκ₂ x) (hαβ x) (hα x) (hβ x)) x₀ := by
    have hind : Topology.IsInducing
        (Subtype.val : { q : Fin 4 → Boundary n // Pairwise fun i j ↦ q i ≠ q j } →
          Fin 4 → Boundary n) := .mk rfl
    exact hind.continuousAt_iff.mpr (continuousAt_pi.mpr hb_c)
  exact continuous_quot_mk.continuousAt.comp hquad_c

private lemma sum_norm_sq_single_quat {m : ℕ} (i : Fin m) (x : ℍ[ℝ]) :
    ∑ k : Fin m, ‖(Pi.single i x : Fin m → ℍ[ℝ]) k‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp

private lemma sum_norm_sq_add_single_quat {m : ℕ} {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) (x y : ℍ[ℝ]) :
    ∑ k : Fin m, ‖(Pi.single i₀ x + Pi.single i₁ y : Fin m → ℍ[ℝ]) k‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
      ‖(Pi.single i₀ x + Pi.single i₁ y : Fin m → ℍ[ℝ]) k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk0, hk1]
  rw [hrest, add_zero]; simp [h01, h01.symm]

private lemma continuous_single_quat {Y : Type*} [TopologicalSpace Y] {m : ℕ} (k : Fin m)
    {g : Y → ℍ[ℝ]} (hg : Continuous g) : Continuous (fun y ↦ (Pi.single k (g y) : Fin m → ℍ[ℝ])) :=
  continuous_pi fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simpa only [Pi.single_eq_same] using hg
    · simp only [Pi.single_eq_of_ne hjk]; exact continuous_const

private lemma continuous_ofReal_quat : Continuous (fun r : ℝ ↦ (r : ℍ[ℝ])) := by
  have h : (fun r : ℝ ↦ (r : ℍ[ℝ])) = fun r : ℝ ↦ r • (1 : ℍ[ℝ]) :=
    funext fun r ↦ by rw [← mul_one (r : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
  rw [h]
  exact continuous_id.smul continuous_const

/-- **Global continuity of `moduliToConfig` (`2 ≤ n`)**: the realization map
`moduliToConfig hn : rawModuliSet n → ConfigSpace n` is continuous across all interior and boundary
strata of `rawModuliSet n`. -/
theorem continuous_moduliToConfig {n : ℕ} (hn : 2 ≤ n) : Continuous (moduliToConfig hn) := by
  have hn1 : 1 ≤ n := by omega
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  set fκ₁ : rawModuliSet n → ℍ[ℝ] := fun q ↦ κ₁OfCoord q.1.1 q.1.2.2.2.1
  set fκ₂ : rawModuliSet n → ℍ[ℝ] := fun q ↦ κOfComplex q.1.2.1 q.1.2.2.1
  set fA : rawModuliSet n → ℝ := fun q ↦ q.1.2.2.2.2
  set fw : rawModuliSet n → ℍ[ℝ] := fun q ↦ 1 + fκ₂ q * expIQuat (-fA q) - fκ₁ q
  set fD : rawModuliSet n → ℝ := fun q ↦ gramDiscriminantQuat (fκ₁ q) (fκ₂ q) (fA q)
  set aSq : rawModuliSet n → ℝ := fun q ↦ 2 * Real.cos (fA q)
  set bSq : rawModuliSet n → ℝ := fun q ↦ -2 * (fκ₁ q * star (fκ₂ q)).re
  have hc_κ₁ : Continuous fκ₁ := continuous_κ₁OfCoord.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val)))))
  have hc_κ₂ : Continuous fκ₂ := continuous_κOfComplex.comp
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  have hc_A : Continuous fA :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val)))
  have hc_w : Continuous fw :=
    (continuous_const.add (hc_κ₂.mul (continuous_expIQuat.comp hc_A.neg))).sub hc_κ₁
  have hc_D : Continuous fD := by
    have heq : fD = fun q ↦ gramDiscriminant q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 :=
      funext fun q ↦ (gramDiscriminant_eq_quat _ _ _ _ _).symm
    rw [heq]; exact continuous_gramDiscriminant.comp continuous_subtype_val
  have hc_aSq : Continuous aSq := continuous_const.mul (Real.continuous_cos.comp hc_A)
  have hc_bSq : Continuous bSq := by
    have hre : Continuous (fun x : ℍ[ℝ] ↦ x.re) :=
      (QuaternionAlgebra.reₗ (R := ℝ) (-1) 0 (-1)).continuous_of_finiteDimensional
    exact continuous_const.mul (hre.comp (hc_κ₁.mul hc_κ₂.star))
  have hκ₁_ne : ∀ q : rawModuliSet n, fκ₁ q ≠ 0 := fun q ↦
    ((quatModuliCond_def n _ _ _).mp (quatModuliCond_of_rawModuliSet q)).2.2.2.1
  have hκ₂_ne : ∀ q : rawModuliSet n, fκ₂ q ≠ 0 := fun q ↦
    ((quatModuliCond_def n _ _ _).mp (quatModuliCond_of_rawModuliSet q)).2.2.2.2.1
  have haSq_nn : ∀ q : rawModuliSet n, 0 ≤ aSq q := fun q ↦ by
    have hA := ((quatModuliCond_def n _ _ _).mp (quatModuliCond_of_rawModuliSet q)).1
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hA.1], hA.2⟩
    dsimp only [aSq]; linarith
  have hbSq_nn : ∀ q : rawModuliSet n, 0 ≤ bSq q := fun q ↦ by
    have hre := ((quatModuliCond_def n _ _ _).mp (quatModuliCond_of_rawModuliSet q)).2.1
    dsimp only [bSq]; linarith
  have hD_cond : ∀ q : rawModuliSet n, if n = 2 then fD q = 0 else fD q ≤ 0 := fun q ↦
    ((quatModuliCond_def n _ _ _).mp (quatModuliCond_of_rawModuliSet q)).2.2.2.2.2
  have hD_le : ∀ q : rawModuliSet n, fD q ≤ 0 := fun q ↦ by
    have hc := hD_cond q; split_ifs at hc with h2; exacts [hc.le, hc]
  rw [continuous_iff_continuousAt]
  intro q₀
  by_cases ha_pos : 0 < aSq q₀
  · set U₁ : Set (rawModuliSet n) := { q | 0 < aSq q }
    have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const hc_aSq
    have hcontOn : ContinuousOn (moduliToConfig hn) U₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      set rU : U₁ → ℝ := fun u ↦ Real.sqrt (aSq u.1)
      have hr_pos : ∀ u : U₁, 0 < rU u := fun u ↦ Real.sqrt_pos.mpr u.2
      have hr_sq : ∀ u : U₁, rU u ^ 2 = aSq u.1 := fun u ↦ Real.sq_sqrt (le_of_lt u.2)
      have hc_r : Continuous rU := Real.continuous_sqrt.comp (hc_aSq.comp continuous_subtype_val)
      have hc_rinv : Continuous (fun u : U₁ ↦ (rU u)⁻¹) := hc_r.inv₀ fun u ↦ (hr_pos u).ne'
      set αU : U₁ → Fin (n - 1) → ℍ[ℝ] := fun u ↦ Pi.single i₀ (rU u : ℍ[ℝ])
      have hc_αU : Continuous αU := continuous_single_quat i₀ (continuous_ofReal_quat.comp hc_r)
      by_cases hn2 : n = 2
      · set βU : U₁ → Fin (n - 1) → ℍ[ℝ] := fun u ↦ Pi.single i₀ ((rU u)⁻¹ • star (fw u.1))
        have hc_βU : Continuous βU :=
          continuous_single_quat i₀ (hc_rinv.smul (hc_w.comp continuous_subtype_val).star)
        have hαβU : ∀ u : U₁, star (βU u) ⬝ᵥ αU u =
            1 + fκ₂ u.1 * expIQuat (-fA u.1) - fκ₁ u.1 := fun u ↦ by
          dsimp only [αU, βU]
          rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same, QuaternionAlgebra.star_smul,
            star_star, smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul,
            inv_mul_cancel₀ (hr_pos u).ne', one_smul]
        have hαU : ∀ u : U₁, ∑ k, ‖αU u k‖ ^ 2 = 2 * Real.cos (fA u.1) := fun u ↦ by
          rw [sum_norm_sq_single_quat, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hr_sq u]
        have hβU : ∀ u : U₁, ∑ k, ‖βU u k‖ ^ 2 = -2 * (fκ₁ u.1 * star (fκ₂ u.1)).re := fun u ↦ by
          rw [sum_norm_sq_single_quat, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_star,
            inv_pow, hr_sq u]
          have hD0 : fD u.1 = 0 := by simpa [hn2] using hD_cond u.1
          have hDeq := gramDiscriminantQuat_eq_norm_sq_add (fκ₁ u.1) (fκ₂ u.1) (fA u.1)
          have hw_sq : ‖fw u.1‖ ^ 2 = aSq u.1 * (-2 * (fκ₁ u.1 * star (fκ₂ u.1)).re) := by
            dsimp only [fD, fw, aSq] at hD0 hDeq ⊢; linarith
          rw [hw_sq, inv_mul_cancel_left₀ u.2.ne']
        rw [continuous_iff_continuousAt]; intro u₀
        have heq : U₁.domRestrict (moduliToConfig hn) = fun u : U₁ ↦
            (⟦polarDistinctQuadruple hn1 (αU u) (βU u) (hκ₁_ne u.1) (hκ₂_ne u.1)
              (hαβU u) (hαU u) (hβU u)⟧ : ConfigSpace n) :=
          funext fun u ↦ (quot_mk_polarDistinctQuadruple_eq_moduliToConfig hn u.1
            (hκ₁_ne u.1) (hκ₂_ne u.1) (hαβU u) (hαU u) (hβU u)).symm
        rw [heq]
        exact continuousAt_quot_mk_of_polar hn1
          (hc_κ₁.comp continuous_subtype_val).continuousAt
          (hc_κ₂.comp continuous_subtype_val).continuousAt
          (hc_A.comp continuous_subtype_val).continuousAt
          hc_αU.continuousAt hc_βU.continuousAt
          (fun u ↦ hκ₁_ne u.1) (fun u ↦ hκ₂_ne u.1) hαβU hαU hβU
      · let i₁ : Fin (n - 1) := ⟨1, by omega⟩
        have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
        set βU : U₁ → Fin (n - 1) → ℍ[ℝ] := fun u ↦
          Pi.single i₀ ((rU u)⁻¹ • star (fw u.1)) +
            Pi.single i₁ ((Real.sqrt (-fD u.1) * (rU u)⁻¹ : ℝ) : ℍ[ℝ])
        have hc_βU : Continuous βU :=
          (continuous_single_quat i₀ (hc_rinv.smul (hc_w.comp continuous_subtype_val).star)).add
            (continuous_single_quat i₁ (continuous_ofReal_quat.comp
              ((Real.continuous_sqrt.comp (hc_D.comp continuous_subtype_val).neg).mul hc_rinv)))
        have hαβU : ∀ u : U₁, star (βU u) ⬝ᵥ αU u =
            1 + fκ₂ u.1 * expIQuat (-fA u.1) - fκ₁ u.1 := fun u ↦ by
          dsimp only [αU, βU]
          rw [dotProduct_single, Pi.star_apply, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne h01, add_zero, QuaternionAlgebra.star_smul, star_star,
            smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul,
            inv_mul_cancel₀ (hr_pos u).ne', one_smul]
        have hαU : ∀ u : U₁, ∑ k, ‖αU u k‖ ^ 2 = 2 * Real.cos (fA u.1) := fun u ↦ by
          rw [sum_norm_sq_single_quat, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hr_sq u]
        have hβU : ∀ u : U₁, ∑ k, ‖βU u k‖ ^ 2 = -2 * (fκ₁ u.1 * star (fκ₂ u.1)).re := fun u ↦ by
          rw [sum_norm_sq_add_single_quat h01, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            norm_star, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, mul_pow,
            Real.sq_sqrt (neg_nonneg.mpr (hD_le u.1)), inv_pow, hr_sq u]
          have hDeq := gramDiscriminantQuat_eq_norm_sq_add (fκ₁ u.1) (fκ₂ u.1) (fA u.1)
          have hsum_sq : ‖fw u.1‖ ^ 2 + -fD u.1 =
              aSq u.1 * (-2 * (fκ₁ u.1 * star (fκ₂ u.1)).re) := by
            dsimp only [fD, fw, aSq] at hDeq ⊢; linarith
          calc (aSq u.1)⁻¹ * ‖fw u.1‖ ^ 2 + -fD u.1 * (aSq u.1)⁻¹
              = (aSq u.1)⁻¹ * (‖fw u.1‖ ^ 2 + -fD u.1) := by ring
            _ = -2 * (fκ₁ u.1 * star (fκ₂ u.1)).re := by
              rw [hsum_sq, inv_mul_cancel_left₀ u.2.ne']
        rw [continuous_iff_continuousAt]; intro u₀
        have heq : U₁.domRestrict (moduliToConfig hn) = fun u : U₁ ↦
            (⟦polarDistinctQuadruple hn1 (αU u) (βU u) (hκ₁_ne u.1) (hκ₂_ne u.1)
              (hαβU u) (hαU u) (hβU u)⟧ : ConfigSpace n) :=
          funext fun u ↦ (quot_mk_polarDistinctQuadruple_eq_moduliToConfig hn u.1
            (hκ₁_ne u.1) (hκ₂_ne u.1) (hαβU u) (hαU u) (hβU u)).symm
        rw [heq]
        exact continuousAt_quot_mk_of_polar hn1
          (hc_κ₁.comp continuous_subtype_val).continuousAt
          (hc_κ₂.comp continuous_subtype_val).continuousAt
          (hc_A.comp continuous_subtype_val).continuousAt
          hc_αU.continuousAt hc_βU.continuousAt
          (fun u ↦ hκ₁_ne u.1) (fun u ↦ hκ₂_ne u.1) hαβU hαU hβU
    exact hcontOn.continuousAt (hU₁_open.mem_nhds ha_pos)
  · by_cases hb_pos : 0 < bSq q₀
    · set U₂ : Set (rawModuliSet n) := { q | 0 < bSq q }
      have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const hc_bSq
      have hcontOn : ContinuousOn (moduliToConfig hn) U₂ := by
        rw [continuousOn_iff_continuous_domRestrict]
        set sU : U₂ → ℝ := fun u ↦ Real.sqrt (bSq u.1)
        have hs_pos : ∀ u : U₂, 0 < sU u := fun u ↦ Real.sqrt_pos.mpr u.2
        have hs_sq : ∀ u : U₂, sU u ^ 2 = bSq u.1 := fun u ↦ Real.sq_sqrt (le_of_lt u.2)
        have hc_s : Continuous sU := Real.continuous_sqrt.comp (hc_bSq.comp continuous_subtype_val)
        have hc_sinv : Continuous (fun u : U₂ ↦ (sU u)⁻¹) := hc_s.inv₀ fun u ↦ (hs_pos u).ne'
        set βU : U₂ → Fin (n - 1) → ℍ[ℝ] := fun u ↦ Pi.single i₀ (sU u : ℍ[ℝ])
        have hc_βU : Continuous βU := continuous_single_quat i₀ (continuous_ofReal_quat.comp hc_s)
        by_cases hn2 : n = 2
        · set αU : U₂ → Fin (n - 1) → ℍ[ℝ] := fun u ↦ Pi.single i₀ ((sU u)⁻¹ • fw u.1)
          have hc_αU : Continuous αU :=
            continuous_single_quat i₀ (hc_sinv.smul (hc_w.comp continuous_subtype_val))
          have hαβU : ∀ u : U₂, star (βU u) ⬝ᵥ αU u =
              1 + fκ₂ u.1 * expIQuat (-fA u.1) - fκ₁ u.1 := fun u ↦ by
            dsimp only [αU, βU]
            rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same, Quaternion.star_coe,
              Quaternion.coe_mul_eq_smul, smul_smul, mul_inv_cancel₀ (hs_pos u).ne', one_smul]
          have hβU : ∀ u : U₂, ∑ k, ‖βU u k‖ ^ 2 = -2 * (fκ₁ u.1 * star (fκ₂ u.1)).re := fun u ↦ by
            rw [sum_norm_sq_single_quat, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hs_sq u]
          have hαU : ∀ u : U₂, ∑ k, ‖αU u k‖ ^ 2 = 2 * Real.cos (fA u.1) := fun u ↦ by
            rw [sum_norm_sq_single_quat, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
              hs_sq u]
            have hD0 : fD u.1 = 0 := by simpa [hn2] using hD_cond u.1
            have hDeq := gramDiscriminantQuat_eq_norm_sq_add (fκ₁ u.1) (fκ₂ u.1) (fA u.1)
            have hw_sq : ‖fw u.1‖ ^ 2 = bSq u.1 * (2 * Real.cos (fA u.1)) := by
              dsimp only [fD, fw, bSq] at hD0 hDeq ⊢; linarith
            rw [hw_sq, inv_mul_cancel_left₀ u.2.ne']
          rw [continuous_iff_continuousAt]; intro u₀
          have heq : U₂.domRestrict (moduliToConfig hn) = fun u : U₂ ↦
              (⟦polarDistinctQuadruple hn1 (αU u) (βU u) (hκ₁_ne u.1) (hκ₂_ne u.1)
                (hαβU u) (hαU u) (hβU u)⟧ : ConfigSpace n) :=
            funext fun u ↦ (quot_mk_polarDistinctQuadruple_eq_moduliToConfig hn u.1
              (hκ₁_ne u.1) (hκ₂_ne u.1) (hαβU u) (hαU u) (hβU u)).symm
          rw [heq]
          exact continuousAt_quot_mk_of_polar hn1
            (hc_κ₁.comp continuous_subtype_val).continuousAt
            (hc_κ₂.comp continuous_subtype_val).continuousAt
            (hc_A.comp continuous_subtype_val).continuousAt
            hc_αU.continuousAt hc_βU.continuousAt
            (fun u ↦ hκ₁_ne u.1) (fun u ↦ hκ₂_ne u.1) hαβU hαU hβU
        · let i₁ : Fin (n - 1) := ⟨1, by omega⟩
          have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
          set αU : U₂ → Fin (n - 1) → ℍ[ℝ] := fun u ↦
            Pi.single i₀ ((sU u)⁻¹ • fw u.1) +
              Pi.single i₁ ((Real.sqrt (-fD u.1) * (sU u)⁻¹ : ℝ) : ℍ[ℝ])
          have hc_αU : Continuous αU :=
            (continuous_single_quat i₀ (hc_sinv.smul (hc_w.comp continuous_subtype_val))).add
              (continuous_single_quat i₁ (continuous_ofReal_quat.comp
                ((Real.continuous_sqrt.comp (hc_D.comp continuous_subtype_val).neg).mul hc_sinv)))
          have hαβU : ∀ u : U₂, star (βU u) ⬝ᵥ αU u =
              1 + fκ₂ u.1 * expIQuat (-fA u.1) - fκ₁ u.1 := fun u ↦ by
            dsimp only [αU, βU]
            rw [star_dotProduct, dotProduct_single, Pi.star_apply, Pi.add_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero, star_mul, Quaternion.star_coe,
              star_star, Quaternion.coe_mul_eq_smul, smul_smul, mul_inv_cancel₀ (hs_pos u).ne',
              one_smul]
          have hβU : ∀ u : U₂, ∑ k, ‖βU u k‖ ^ 2 = -2 * (fκ₁ u.1 * star (fκ₂ u.1)).re := fun u ↦ by
            rw [sum_norm_sq_single_quat, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hs_sq u]
          have hαU : ∀ u : U₂, ∑ k, ‖αU u k‖ ^ 2 = 2 * Real.cos (fA u.1) := fun u ↦ by
            rw [sum_norm_sq_add_single_quat h01, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
              Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, mul_pow,
              Real.sq_sqrt (neg_nonneg.mpr (hD_le u.1)), inv_pow, hs_sq u]
            have hDeq := gramDiscriminantQuat_eq_norm_sq_add (fκ₁ u.1) (fκ₂ u.1) (fA u.1)
            have hsum_sq : ‖fw u.1‖ ^ 2 + -fD u.1 = bSq u.1 * (2 * Real.cos (fA u.1)) := by
              dsimp only [fD, fw, bSq] at hDeq ⊢; linarith
            calc (bSq u.1)⁻¹ * ‖fw u.1‖ ^ 2 + -fD u.1 * (bSq u.1)⁻¹
                = (bSq u.1)⁻¹ * (‖fw u.1‖ ^ 2 + -fD u.1) := by ring
              _ = 2 * Real.cos (fA u.1) := by
                rw [hsum_sq, inv_mul_cancel_left₀ u.2.ne']
          rw [continuous_iff_continuousAt]; intro u₀
          have heq : U₂.domRestrict (moduliToConfig hn) = fun u : U₂ ↦
              (⟦polarDistinctQuadruple hn1 (αU u) (βU u) (hκ₁_ne u.1) (hκ₂_ne u.1)
                (hαβU u) (hαU u) (hβU u)⟧ : ConfigSpace n) :=
            funext fun u ↦ (quot_mk_polarDistinctQuadruple_eq_moduliToConfig hn u.1
              (hκ₁_ne u.1) (hκ₂_ne u.1) (hαβU u) (hαU u) (hβU u)).symm
          rw [heq]
          exact continuousAt_quot_mk_of_polar hn1
            (hc_κ₁.comp continuous_subtype_val).continuousAt
            (hc_κ₂.comp continuous_subtype_val).continuousAt
            (hc_A.comp continuous_subtype_val).continuousAt
            hc_αU.continuousAt hc_βU.continuousAt
            (fun u ↦ hκ₁_ne u.1) (fun u ↦ hκ₂_ne u.1) hαβU hαU hβU
      exact hcontOn.continuousAt (hU₂_open.mem_nhds hb_pos)
    · have ha0 : aSq q₀ = 0 := le_antisymm (not_lt.mp ha_pos) (haSq_nn q₀)
      have hb0 : bSq q₀ = 0 := le_antisymm (not_lt.mp hb_pos) (hbSq_nn q₀)
      set αCh : rawModuliSet n → Fin (n - 1) → ℍ[ℝ] := fun q ↦
        (exists_alpha_beta_of_quatModuliCond hn (quatModuliCond_of_rawModuliSet q)).choose
      set βCh : rawModuliSet n → Fin (n - 1) → ℍ[ℝ] := fun q ↦
        (exists_alpha_beta_of_quatModuliCond hn
          (quatModuliCond_of_rawModuliSet q)).choose_spec.choose
      have hspec : ∀ q : rawModuliSet n,
          star (βCh q) ⬝ᵥ αCh q = 1 + fκ₂ q * expIQuat (-fA q) - fκ₁ q ∧
          (∑ k, ‖αCh q k‖ ^ 2 = 2 * Real.cos (fA q)) ∧
          (∑ k, ‖βCh q k‖ ^ 2 = -2 * (fκ₁ q * star (fκ₂ q)).re) := fun q ↦
        (exists_alpha_beta_of_quatModuliCond hn
          (quatModuliCond_of_rawModuliSet q)).choose_spec.choose_spec
      have hα_le : ∀ q k, ‖αCh q k‖ ≤ Real.sqrt (aSq q) := fun q k ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖αCh q j‖) (Finset.mem_univ k)
        exact hle.trans_eq (hspec q).2.1
      have hβ_le : ∀ q k, ‖βCh q k‖ ≤ Real.sqrt (bSq q) := fun q k ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖βCh q j‖) (Finset.mem_univ k)
        exact hle.trans_eq (hspec q).2.2
      have hα_c : ContinuousAt αCh q₀ := continuousAt_pi.mpr fun k ↦ by
        have h0 : αCh q₀ k = 0 := norm_eq_zero.mp
          (le_antisymm ((hα_le q₀ k).trans_eq (by simp [ha0])) (norm_nonneg _))
        rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
        have hlim : Tendsto (fun q ↦ Real.sqrt (aSq q)) (𝓝 q₀) (𝓝 0) := by
          have hc := ((Real.continuous_sqrt.comp hc_aSq).continuousAt (x := q₀)).tendsto
          simpa [Function.comp_def, ha0] using hc
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun q ↦ norm_nonneg _) (fun q ↦ hα_le q k)
      have hβ_c : ContinuousAt βCh q₀ := continuousAt_pi.mpr fun k ↦ by
        have h0 : βCh q₀ k = 0 := norm_eq_zero.mp
          (le_antisymm ((hβ_le q₀ k).trans_eq (by simp [hb0])) (norm_nonneg _))
        rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
        have hlim : Tendsto (fun q ↦ Real.sqrt (bSq q)) (𝓝 q₀) (𝓝 0) := by
          have hc := ((Real.continuous_sqrt.comp hc_bSq).continuousAt (x := q₀)).tendsto
          simpa [Function.comp_def, hb0] using hc
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun q ↦ norm_nonneg _) (fun q ↦ hβ_le q k)
      have heq : moduliToConfig hn = fun q : rawModuliSet n ↦
          (⟦polarDistinctQuadruple hn1 (αCh q) (βCh q) (hκ₁_ne q) (hκ₂_ne q)
            (hspec q).1 (hspec q).2.1 (hspec q).2.2⟧ : ConfigSpace n) :=
        funext fun q ↦ (quot_mk_polarDistinctQuadruple_eq_moduliToConfig hn q
          (hκ₁_ne q) (hκ₂_ne q) (hspec q).1 (hspec q).2.1 (hspec q).2.2).symm
      rw [heq]
      exact continuousAt_quot_mk_of_polar hn1 hc_κ₁.continuousAt hc_κ₂.continuousAt
        hc_A.continuousAt hα_c hβ_c hκ₁_ne hκ₂_ne
        (fun q ↦ (hspec q).1) (fun q ↦ (hspec q).2.1) (fun q ↦ (hspec q).2.2)

end Papers.arxiv_1505_01240
