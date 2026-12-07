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
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_1505_01240.ConfigSpaceEquiv
import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.QuaternionicProjectiveSpace.Charts

/-!
# Generic Stratum Homeomorphism and Boundary Jump of `configTauSharp`

Openness of the generic configuration stratum `genConfigSet hn` (`0 < t ∧ 0 < A`), local smooth
chart recovery of the sharp moduli tuple, the generic-stratum homeomorphism
`genConfigHomeomorph : GenConfigSpace hn ≃ₜ genModuliSet n`, and explicit
proof of discontinuity of `configTauSharp` along `t → 0⁺` for Wensheng Cao, *Congruence classes
of points in quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1505_01240.genConfigSet`, `genConfigSet_def`, `mem_genConfigSet_iff`,
  `GenConfigSpace`, `isOpen_genConfigSet`, `continuousOn_configTauSharp_genConfigSet`,
  `genConfigHomeomorph`, `nonempty_genConfigSpace`: generic stratum openness and homeomorphism
  onto `genModuliSet n`.
* `Papers.arxiv_1505_01240.not_continuous_val_configTauSharp`,
  `not_continuous_configTauSharp`: global discontinuity of `configTauSharp` at `t = 0`.

## Source correspondence

* `\label{thm-moduli}` (`main.tex:240–242, 917–995`): `genConfigSet`, `GenConfigSpace`,
  `isOpen_genConfigSet`, `continuousOn_configTauSharp_genConfigSet`, `genConfigHomeomorph`,
  `not_continuous_configTauSharp`.

## Formalization notes

* Along `t → 0⁺` with `0 < A`, the secondary `σ`-branch jump makes `configTauSharp` discontinuous
  at `t = 0` (`not_continuous_configTauSharp`), while the inverse `moduliToConfig` is globally
  continuous on `rawModuliSet n` (`continuous_moduliToConfig`) and `genConfigHomeomorph` gives a
  homeomorphism on the open generic stratum `0 < t ∧ 0 < A`.
-/

public section

open Filter Matrix QuaternionicHyperbolic Real Set Topology
open scoped Matrix Quaternion

namespace Papers.arxiv_1505_01240

local notation "HVec[" m "]" => Fin (m + 1) → ℍ[ℝ]
local notation "HQuad[" m "]" => Fin 4 → Fin (m + 1) → ℍ[ℝ]
local notation "cB" => coeBoundary
local notation "hF" => hermForm
local notation "vSc" => vecScale
local notation "mGM" => modelGramMatrix

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨_ + 4, h⟩ => absurd h (by omega)

private lemma qext {a b : ℍ[ℝ]} (h1 : a.re = b.re) (h2 : a.imI = b.imI) (h3 : a.imJ = b.imJ)
    (h4 : a.imK = b.imK) : a = b := QuaternionAlgebra.ext h1 h2 h3 h4

private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_self_mul_star (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul]; ring

private lemma continuous_ofReal_quat : Continuous (fun r : ℝ ↦ (r : ℍ[ℝ])) := by
  have h : (fun r : ℝ ↦ (r : ℍ[ℝ])) = fun r : ℝ ↦ r • (1 : ℍ[ℝ]) :=
    funext fun r ↦ by rw [← mul_one (r : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
  rw [h]
  exact continuous_id.smul continuous_const

private noncomputable def rawStepVec {n : ℕ} (pVec : HQuad[n]) : HQuad[n] :=
  let w := hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec))
  let s : ℝ := Real.sqrt ‖w‖
  ![vSc (pVec 0) ((s⁻¹ : ℝ) : ℍ[ℝ]),
    vSc (pVec 1) (stepOneLambda₂ pVec * (s : ℍ[ℝ])),
    vSc (pVec 2) (stepOneLambda₃ pVec * ((s⁻¹ : ℝ) : ℍ[ℝ])),
    vSc (pVec 3) (stepOneLambda₄ pVec * (s : ℍ[ℝ]))]

private noncomputable def rawOmega₁ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  hF (rawStepVec pVec 0) (rawStepVec pVec 3)

private noncomputable def rawOmega₂ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  hF (rawStepVec pVec 1) (rawStepVec pVec 3)

private noncomputable def rawOmega₃ {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  hF (rawStepVec pVec 0) (rawStepVec pVec 2)

private noncomputable def rawA {n : ℕ} (pVec : HQuad[n]) : ℝ :=
  Real.arccos (-(rawOmega₃ pVec).re)

private noncomputable def rawUnitI {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  let ω₃ := rawOmega₃ pVec
  (Real.sin (rawA pVec))⁻¹ • (-ω₃ - ((-ω₃.re : ℝ) : ℍ[ℝ]))

private noncomputable def rawJPart {n : ℕ} (pVec : HQuad[n]) : ℍ[ℝ] :=
  let ω₁ := rawOmega₁ pVec; let I' := rawUnitI pVec
  ω₁ - (ω₁.re : ℍ[ℝ]) + (ω₁ * I').re • I'

private noncomputable def rawT {n : ℕ} (pVec : HQuad[n]) : ℝ := ‖rawJPart pVec‖

private noncomputable def rawTuple {n : ℕ} (pVec : HQuad[n]) : ℂ × ℂ × ℂ × ℝ × ℝ :=
  let ω₁ := rawOmega₁ pVec; let ω₂ := rawOmega₂ pVec
  let I' := rawUnitI pVec; let t := rawT pVec
  let J' := t⁻¹ • rawJPart pVec; let K' := I' * J'
  (⟨ω₁.re, -(ω₁ * I').re⟩, ⟨ω₂.re, -(ω₂ * I').re⟩,
    ⟨-(ω₂ * J').re, -(ω₂ * K').re⟩, t, rawA pVec)

private lemma rawStepVec_unitary_conj {n : ℕ} (hn : 1 ≤ n) (p : DistinctBoundaryQuadruple n)
    {pVec : HQuad[n]} (hpLift : ∀ i, IsLift (cB (p.1 i)) (pVec i)) :
    let q := tauSharp hn p.1 p.2
    ∃ μ : ℍ[ℝ], star μ * μ = 1 ∧ μ * star μ = 1 ∧
      rawOmega₃ pVec = μ * (-expIQuat q.2.2.2.2) * star μ ∧
      rawOmega₁ pVec = μ * κ₁OfCoord q.1 q.2.2.2.1 * star μ ∧
      rawOmega₂ pVec = μ * κOfComplex q.2.1 q.2.2.1 * star μ := by
  intro q
  have hne : ∀ i j : Fin 4, i ≠ j → hF (pVec i) (pVec j) ≠ 0 := fun i j hij ↦
    hermForm_ne_zero_of_ne hn (fun h ↦ p.2 hij (coeBoundary_injective n h)) (hpLift i) (hpLift j)
  set g₀₁ := hF (pVec 0) (pVec 1); set g₁₂ := hF (pVec 1) (pVec 2); set g₂₃ := hF (pVec 2) (pVec 3)
  have hg₀₁ : g₀₁ ≠ 0 := hne 0 1 (by decide)
  have hg₁₂ : g₁₂ ≠ 0 := hne 1 2 (by decide)
  have hg₂₃ : g₂₃ ≠ 0 := hne 2 3 (by decide)
  have hs₁₀ : hF (pVec 1) (pVec 0) = star g₀₁ := hermForm_conj_symm _ _
  have hs₂₁ : hF (pVec 2) (pVec 1) = star g₁₂ := hermForm_conj_symm _ _
  have hs₃₂ : hF (pVec 3) (pVec 2) = star g₂₃ := hermForm_conj_symm _ _
  have hl₂_eq : stepOneLambda₂ pVec = (star g₀₁)⁻¹ := by rw [stepOneLambda₂_def, hs₁₀]
  have hl₃_eq : stepOneLambda₃ pVec = (star g₁₂)⁻¹ * g₀₁ := by rw [stepOneLambda₃_def, hs₂₁]
  have hl₄_eq : stepOneLambda₄ pVec = (star g₂₃)⁻¹ * g₁₂ * (star g₀₁)⁻¹ := by
    rw [stepOneLambda₄_def, hs₃₂, hs₁₀]
  have hl₂_ne : stepOneLambda₂ pVec ≠ 0 := hl₂_eq ▸ inv_ne_zero (star_ne_zero.mpr hg₀₁)
  have hl₃_ne : stepOneLambda₃ pVec ≠ 0 :=
    hl₃_eq ▸ mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hg₁₂)) hg₀₁
  have hl₄_ne : stepOneLambda₄ pVec ≠ 0 := hl₄_eq ▸ mul_ne_zero
    (mul_ne_zero (inv_ne_zero (star_ne_zero.mpr hg₂₃)) hg₁₂) (inv_ne_zero (star_ne_zero.mpr hg₀₁))
  set w : ℍ[ℝ] := hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec))
  have hw_eq : w = (‖g₁₂‖ ^ 2)⁻¹ • hermTriple (pVec 0) (pVec 1) (pVec 2) := by
    have hinv : g₁₂⁻¹ = (‖g₁₂‖ ^ 2)⁻¹ • star g₁₂ := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ← sq]
    change hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec)) = _
    rw [hermForm_vecScale_right, hl₃_eq, star_mul, star_inv₀, star_star, hinv, hermTriple_def,
      hs₁₀, hs₂₁]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hT_ne := hermTriple_ne_zero hn (fun h ↦ p.2 (by decide) (coeBoundary_injective n h))
    (fun h ↦ p.2 (by decide) (coeBoundary_injective n h))
    (fun h ↦ p.2 (by decide) (coeBoundary_injective n h)) (hpLift 0) (hpLift 1) (hpLift 2)
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    exact smul_ne_zero (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg₁₂))).ne' hT_ne
  set s : ℝ := Real.sqrt ‖w‖
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (norm_pos_iff.mpr hw_ne)
  have hs_coe : (s : ℍ[ℝ]) ≠ 0 := fun h ↦
    hs_pos.ne' (by simpa using congrArg QuaternionAlgebra.re h)
  have hsinv_coe : ((s⁻¹ : ℝ) : ℍ[ℝ]) ≠ 0 := fun h ↦ by
    have hr := congrArg QuaternionAlgebra.re h
    rw [Quaternion.re_coe, Quaternion.re_zero] at hr
    exact (inv_ne_zero hs_pos.ne') hr
  have hs_mul_inv : (s : ℍ[ℝ]) * ((s⁻¹ : ℝ) : ℍ[ℝ]) = 1 := by
    rw [← Quaternion.coe_mul, mul_inv_cancel₀ hs_pos.ne', Quaternion.coe_one]
  have hinv_mul_s : ((s⁻¹ : ℝ) : ℍ[ℝ]) * (s : ℍ[ℝ]) = 1 := by
    rw [← Quaternion.coe_mul, inv_mul_cancel₀ hs_pos.ne', Quaternion.coe_one]
  set m := rawStepVec pVec
  have hmLift : ∀ i, IsLift (cB (p.1 i)) (m i) := fin4_cases
    ((hpLift 0).vecScale hsinv_coe)
    ((hpLift 1).vecScale (mul_ne_zero hl₂_ne hs_coe))
    ((hpLift 2).vecScale (mul_ne_zero hl₃_ne hsinv_coe))
    ((hpLift 3).vecScale (mul_ne_zero hl₄_ne hs_coe))
  have hm01 : hF (m 0) (m 1) = 1 := by
    change hF (vSc (pVec 0) ((s⁻¹ : ℝ) : ℍ[ℝ]))
      (vSc (pVec 1) (stepOneLambda₂ pVec * (s : ℍ[ℝ]))) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, hl₂_eq,
      show hF (pVec 0) (pVec 1) = g₀₁ from rfl]
    simp only [star_mul, star_inv₀, star_star, Quaternion.star_coe, mul_assoc,
      inv_mul_cancel_left₀ hg₀₁, hs_mul_inv]
  have hm12 : hF (m 1) (m 2) = 1 := by
    change hF (vSc (pVec 1) (stepOneLambda₂ pVec * (s : ℍ[ℝ])))
      (vSc (pVec 2) (stepOneLambda₃ pVec * ((s⁻¹ : ℝ) : ℍ[ℝ]))) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, hl₂_eq, hl₃_eq,
      show hF (pVec 1) (pVec 2) = g₁₂ from rfl]
    simp only [star_mul, star_inv₀, star_star, Quaternion.star_coe, mul_assoc,
      inv_mul_cancel_left₀ hg₁₂, mul_inv_cancel_left₀ (star_ne_zero.mpr hg₀₁), hinv_mul_s]
  have hm23 : hF (m 2) (m 3) = 1 := by
    change hF (vSc (pVec 2) (stepOneLambda₃ pVec * ((s⁻¹ : ℝ) : ℍ[ℝ])))
      (vSc (pVec 3) (stepOneLambda₄ pVec * (s : ℍ[ℝ]))) = 1
    rw [hermForm_vecScale_right, hermForm_vecScale_left, hl₃_eq, hl₄_eq,
      show hF (pVec 2) (pVec 3) = g₂₃ from rfl]
    simp only [star_mul, star_inv₀, star_star, Quaternion.star_coe, mul_assoc,
      inv_mul_cancel_left₀ hg₂₃, mul_inv_cancel_left₀ (star_ne_zero.mpr hg₁₂),
      inv_mul_cancel_left₀ hg₀₁, hs_mul_inv]
  have hm02_norm : ‖rawOmega₃ pVec‖ = 1 := by
    change ‖hF (vSc (pVec 0) ((s⁻¹ : ℝ) : ℍ[ℝ]))
      (vSc (pVec 2) (stepOneLambda₃ pVec * ((s⁻¹ : ℝ) : ℍ[ℝ])))‖ = 1
    rw [← vecScale_mul (pVec 2), hermForm_vecScale_right, hermForm_vecScale_left,
      Quaternion.star_coe, show hF (pVec 0) (vSc (pVec 2) (stepOneLambda₃ pVec)) = w from rfl,
      norm_mul, norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
    have hs2 : s ^ 2 = ‖w‖ := Real.sq_sqrt (norm_nonneg w)
    field_simp [hs_pos.ne']; linarith
  obtain ⟨nVec, hnLift, hnG⟩ := exists_isLift_gramMatrix_eq_normalizedGramMatrix hn p.1 p.2
  rw [normalizedGramMatrix_def] at hnG
  choose d hd hveq using fun i ↦ (hmLift i).eq_vecScale (hnLift i)
  have hEnt : ∀ i j, star (d j) * hF (m i) (m j) * d i =
      mGM (κ₁OfCoord q.1 q.2.2.2.1) (κOfComplex q.2.1 q.2.2.1) q.2.2.2.2 i j := fun i j ↦ by
    rw [← gramMatrix_apply m, ← gramMatrix_vecScale, ← funext hveq, hnG]
  have hd01 : star (d 1) * d 0 = 1 := by simpa [hm01] using hEnt 0 1
  have hd12 : star (d 2) * d 1 = 1 := by simpa [hm12] using hEnt 1 2
  have hd23 : star (d 3) * d 2 = 1 := by simpa [hm23] using hEnt 2 3
  have hd2_eq : d 2 = d 0 := by
    have hs1 : star (d 1) = (d 0)⁻¹ := by
      rw [← one_mul (d 0)⁻¹, ← hd01, mul_inv_cancel_right₀ (hd 0)]
    have h12' : star (d 1) * d 2 = 1 := by simpa using congrArg star hd12
    rw [hs1] at h12'
    rw [← one_mul (d 2), ← mul_inv_cancel₀ (hd 0), mul_assoc, h12', mul_one]
  have h02 := hEnt 0 2
  rw [hd2_eq, modelGramMatrix_zero_two] at h02
  have hd0_norm : ‖d 0‖ = 1 := by
    have hn_eq := congrArg norm h02
    change ‖star (d 0) * rawOmega₃ pVec * d 0‖ = ‖-expIQuat q.2.2.2.2‖ at hn_eq
    simp only [norm_mul, _root_.norm_star, hm02_norm, norm_neg, norm_expIQuat, mul_one] at hn_eq
    nlinarith [norm_nonneg (d 0)]
  set μ := d 0
  have hμ1 : star μ * μ = 1 := by rw [q_star_mul_self, hd0_norm, one_pow, Quaternion.coe_one]
  have hμ2 : μ * star μ = 1 := by rw [q_self_mul_star, hd0_norm, one_pow, Quaternion.coe_one]
  have hd1_eq : d 1 = μ := star_injective <| by
    rw [← mul_one (star (d 1)), ← hμ2, ← mul_assoc, hd01, one_mul]
  have hd3_eq : d 3 = μ := star_injective <| by
    rw [hd2_eq] at hd23
    rw [← mul_one (star (d 3)), ← hμ2, ← mul_assoc, hd23, one_mul]
  have hconj_inv : ∀ x y : ℍ[ℝ], star μ * x * μ = y → x = μ * y * star μ := fun x y hxy ↦ by
    calc x = (μ * star μ) * x * (μ * star μ) := by rw [hμ2, one_mul, mul_one]
      _ = μ * (star μ * x * μ) * star μ := by simp only [mul_assoc]
      _ = μ * y * star μ := by rw [hxy]
  have h03 : star μ * rawOmega₁ pVec * μ = κ₁OfCoord q.1 q.2.2.2.1 := by
    have h : star (d 3) * rawOmega₁ pVec * μ = mGM (κ₁OfCoord q.1 q.2.2.2.1)
        (κOfComplex q.2.1 q.2.2.1) q.2.2.2.2 0 3 := hEnt 0 3
    rw [hd3_eq, modelGramMatrix_zero_three] at h
    exact h
  have h13 : star μ * rawOmega₂ pVec * μ = κOfComplex q.2.1 q.2.2.1 := by
    have h : star (d 3) * rawOmega₂ pVec * d 1 = mGM (κ₁OfCoord q.1 q.2.2.2.1)
        (κOfComplex q.2.1 q.2.2.1) q.2.2.2.2 1 3 := hEnt 1 3
    rw [hd3_eq, hd1_eq, modelGramMatrix_one_three] at h
    exact h
  exact ⟨μ, hμ1, hμ2, hconj_inv _ _ h02, hconj_inv _ _ h03, hconj_inv _ _ h13⟩

private lemma rawTuple_recovery {n : ℕ} (hn : 1 ≤ n) (p : DistinctBoundaryQuadruple n)
    {pVec : HQuad[n]} (hpLift : ∀ i, IsLift (cB (p.1 i)) (pVec i)) :
    let q := tauSharp hn p.1 p.2
    rawA pVec = q.2.2.2.2 ∧
      (0 < q.2.2.2.2 → rawT pVec = q.2.2.2.1) ∧
      (0 < q.2.2.2.1 → 0 < q.2.2.2.2 → rawTuple pVec = q) := by
  intro q
  obtain ⟨hA_mem, ht_nn, _, _⟩ := tauSharp_spec hn p.1 p.2
  obtain ⟨μ, hμ1, hμ2, hω₃, hω₁, hω₂⟩ := rawStepVec_unitary_conj hn p hpLift
  rcases hq_eq : tauSharp hn p.1 p.2 with ⟨c₁, c₂, c₃, t, A⟩
  change rawA pVec = (tauSharp hn p.1 p.2).2.2.2.2 ∧
    (0 < (tauSharp hn p.1 p.2).2.2.2.2 → rawT pVec = (tauSharp hn p.1 p.2).2.2.2.1) ∧
    (0 < (tauSharp hn p.1 p.2).2.2.2.1 → 0 < (tauSharp hn p.1 p.2).2.2.2.2 →
      rawTuple pVec = tauSharp hn p.1 p.2)
  change rawOmega₃ pVec = μ * -expIQuat (tauSharp hn p.1 p.2).2.2.2.2 * star μ at hω₃
  change rawOmega₁ pVec =
    μ * κ₁OfCoord (tauSharp hn p.1 p.2).1 (tauSharp hn p.1 p.2).2.2.2.1 * star μ at hω₁
  change rawOmega₂ pVec =
    μ * κOfComplex (tauSharp hn p.1 p.2).2.1 (tauSharp hn p.1 p.2).2.2.1 * star μ at hω₂
  rw [hq_eq] at hA_mem ht_nn hω₃ hω₁ hω₂ ⊢
  dsimp only at hA_mem ht_nn hω₃ hω₁ hω₂ ⊢
  have hre_conj : ∀ x : ℍ[ℝ], (μ * x * star μ).re = x.re := fun x ↦ by
    rw [q_re_mul_comm (μ * x) (star μ), ← mul_assoc, hμ1, one_mul]
  have hmul_conj : ∀ x y : ℍ[ℝ], (μ * x * star μ) * (μ * y * star μ) = μ * (x * y) * star μ :=
    fun x y ↦ by simp only [mul_assoc]; rw [← mul_assoc (star μ), hμ1, one_mul]
  have hnorm_μ : ‖μ‖ = 1 := by
    have hr := congrArg QuaternionAlgebra.re hμ1
    rw [q_star_mul_self, Quaternion.re_coe, Quaternion.re_one] at hr
    nlinarith [norm_nonneg μ]
  have hω₃_re : (rawOmega₃ pVec).re = -Real.cos A := by
    rw [hω₃, hre_conj, QuaternionAlgebra.re_neg, re_expIQuat]
  have hA_rec : rawA pVec = A := by
    rw [rawA, hω₃_re, neg_neg]
    exact Real.arccos_cos hA_mem.1 (by linarith [Real.pi_pos, hA_mem.2])
  refine ⟨hA_rec, fun hA_pos ↦ ?_, fun ht_pos hA_pos ↦ ?_⟩
  · have hsin_pos : 0 < Real.sin A :=
      Real.sin_pos_of_pos_of_lt_pi hA_pos (by linarith [Real.pi_pos, hA_mem.2])
    let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    have hexp_split : -(-expIQuat A) - (Real.cos A : ℍ[ℝ]) = Real.sin A • qi :=
      qext (by simp [qi]) (by simp [qi]) (by simp [qi]) (by simp [qi])
    have hI_eq : rawUnitI pVec = μ * qi * star μ := by
      rw [rawUnitI, hA_rec, hω₃_re, neg_neg, hω₃,
        show -(μ * (-expIQuat A) * star μ) - (Real.cos A : ℍ[ℝ]) =
          μ * (-(-expIQuat A) - (Real.cos A : ℍ[ℝ])) * star μ by
          simp only [mul_sub, sub_mul, neg_mul, mul_neg, neg_neg]
          rw [← Quaternion.coe_commutes (Real.cos A) μ,
            mul_assoc (Real.cos A : ℍ[ℝ]) μ (star μ), hμ2, mul_one],
        hexp_split, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hsin_pos.ne',
        one_smul]
    have hω₁_re : (rawOmega₁ pVec).re = c₁.re := by rw [hω₁, hre_conj, re_κ₁OfCoord]
    have hω₁_I : (rawOmega₁ pVec * rawUnitI pVec).re = -c₁.im := by
      rw [hω₁, hI_eq, hmul_conj, hre_conj]
      simp [qi]
    have hκ₁_sub : κ₁OfCoord c₁ t - (c₁.re : ℍ[ℝ]) + (-c₁.im) • qi = t • qj :=
      qext (by simp [qi, qj]) (by simp [qi, qj]) (by simp [qi, qj]) (by simp [qi, qj])
    have hJPart : rawJPart pVec = t • (μ * qj * star μ) := by
      rw [rawJPart, hω₁_re, hω₁_I, hI_eq, hω₁]
      calc μ * κ₁OfCoord c₁ t * star μ - (c₁.re : ℍ[ℝ]) + (-c₁.im) • (μ * qi * star μ)
          = μ * (κ₁OfCoord c₁ t - (c₁.re : ℍ[ℝ]) + (-c₁.im) • qi) * star μ := by
            rw [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
              ← Quaternion.coe_commutes c₁.re μ,
              mul_assoc (c₁.re : ℍ[ℝ]) μ (star μ), hμ2, mul_one]
        _ = t • (μ * qj * star μ) := by rw [hκ₁_sub, mul_smul_comm, smul_mul_assoc]
    have hqj_norm : ‖qj‖ = 1 := by
      have h : ‖qj‖ ^ 2 = 1 := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [qj]
      nlinarith [norm_nonneg qj]
    rw [rawT, hJPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, norm_mul, norm_mul,
      _root_.norm_star, hnorm_μ, hqj_norm]
    ring
  · have hsin_pos : 0 < Real.sin A :=
      Real.sin_pos_of_pos_of_lt_pi hA_pos (by linarith [Real.pi_pos, hA_mem.2])
    let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩; let qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    have hexp_split : -(-expIQuat A) - (Real.cos A : ℍ[ℝ]) = Real.sin A • qi :=
      qext (by simp [qi]) (by simp [qi]) (by simp [qi]) (by simp [qi])
    have hI_eq : rawUnitI pVec = μ * qi * star μ := by
      rw [rawUnitI, hA_rec, hω₃_re, neg_neg, hω₃,
        show -(μ * (-expIQuat A) * star μ) - (Real.cos A : ℍ[ℝ]) =
          μ * (-(-expIQuat A) - (Real.cos A : ℍ[ℝ])) * star μ by
          simp only [mul_sub, sub_mul, neg_mul, mul_neg, neg_neg]
          rw [← Quaternion.coe_commutes (Real.cos A) μ,
            mul_assoc (Real.cos A : ℍ[ℝ]) μ (star μ), hμ2, mul_one],
        hexp_split, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hsin_pos.ne',
        one_smul]
    have hω₁_re : (rawOmega₁ pVec).re = c₁.re := by rw [hω₁, hre_conj, re_κ₁OfCoord]
    have hω₁_I : (rawOmega₁ pVec * rawUnitI pVec).re = -c₁.im := by
      rw [hω₁, hI_eq, hmul_conj, hre_conj]; simp [qi]
    have hκ₁_sub : κ₁OfCoord c₁ t - (c₁.re : ℍ[ℝ]) + (-c₁.im) • qi = t • qj :=
      qext (by simp [qi, qj]) (by simp [qi, qj]) (by simp [qi, qj]) (by simp [qi, qj])
    have hJPart : rawJPart pVec = t • (μ * qj * star μ) := by
      rw [rawJPart, hω₁_re, hω₁_I, hI_eq, hω₁]
      calc μ * κ₁OfCoord c₁ t * star μ - (c₁.re : ℍ[ℝ]) + (-c₁.im) • (μ * qi * star μ)
          = μ * (κ₁OfCoord c₁ t - (c₁.re : ℍ[ℝ]) + (-c₁.im) • qi) * star μ := by
            rw [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
              ← Quaternion.coe_commutes c₁.re μ,
              mul_assoc (c₁.re : ℍ[ℝ]) μ (star μ), hμ2, mul_one]
        _ = t • (μ * qj * star μ) := by rw [hκ₁_sub, mul_smul_comm, smul_mul_assoc]
    have hqj_norm : ‖qj‖ = 1 := by
      have h : ‖qj‖ ^ 2 = 1 := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [qj]
      nlinarith [norm_nonneg qj]
    have ht_rec : rawT pVec = t := by
      rw [rawT, hJPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, norm_mul, norm_mul,
        _root_.norm_star, hnorm_μ, hqj_norm]; ring
    have hJ_eq : t⁻¹ • rawJPart pVec = μ * qj * star μ := by
      rw [hJPart, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    have hK_eq : rawUnitI pVec * (t⁻¹ • rawJPart pVec) = μ * qk * star μ := by
      rw [hI_eq, hJ_eq, hmul_conj]
      have hijk : qi * qj = qk := qext (by simp [qi, qj, qk]) (by simp [qi, qj, qk])
        (by simp [qi, qj, qk]) (by simp [qi, qj, qk])
      rw [hijk]
    have hc₁_rec : (⟨(rawOmega₁ pVec).re, -(rawOmega₁ pVec * rawUnitI pVec).re⟩ : ℂ) = c₁ := by
      rw [hω₁_re, hω₁_I, neg_neg]
    have hc₂_rec : (⟨(rawOmega₂ pVec).re, -(rawOmega₂ pVec * rawUnitI pVec).re⟩ : ℂ) = c₂ := by
      have hr : (rawOmega₂ pVec).re = c₂.re := by rw [hω₂, hre_conj, re_κOfComplex]
      have hi : (rawOmega₂ pVec * rawUnitI pVec).re = -c₂.im := by
        rw [hω₂, hI_eq, hmul_conj, hre_conj]; simp [qi]
      rw [hr, hi, neg_neg]
    have hc₃_rec :
        (⟨-(rawOmega₂ pVec * (t⁻¹ • rawJPart pVec)).re,
          -(rawOmega₂ pVec * (rawUnitI pVec * (t⁻¹ • rawJPart pVec))).re⟩ : ℂ) = c₃ := by
      have hj : (rawOmega₂ pVec * (t⁻¹ • rawJPart pVec)).re = -c₃.re := by
        rw [hω₂, hJ_eq, hmul_conj, hre_conj]; simp [qj]
      have hk : (rawOmega₂ pVec * (rawUnitI pVec * (t⁻¹ • rawJPart pVec))).re = -c₃.im := by
        rw [hω₂, hK_eq, hmul_conj, hre_conj]; simp [qk]
      rw [hj, hk, neg_neg, neg_neg]
    rw [rawTuple, ht_rec, hA_rec, hc₁_rec, hc₂_rec, hc₃_rec]

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι)
    {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_hermForm (n : ℕ) :
    Continuous (fun x : HVec[n] × HVec[n] ↦ hF x.1 x.2) := by
  have h : (fun x : HVec[n] × HVec[n] ↦ hF x.1 x.2) =
      fun x ↦ ∑ i : Fin (n + 1), star (x.2 i) * ∑ j : Fin (n + 1), siegelJ n i j * x.1 j :=
    funext fun x ↦ by simp only [hermForm_def, dotProduct, mulVec, Pi.star_apply]
  rw [h]
  refine continuous_finset_sum' _ fun i _ ↦ Continuous.mul ?_ ?_
  · exact ((continuous_apply i).comp continuous_snd).star
  · exact continuous_finset_sum' _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_fst)

private lemma continuous_vecScale (n : ℕ) :
    Continuous (fun x : HVec[n] × ℍ[ℝ] ↦ vSc x.1 x.2) :=
  continuous_pi fun i ↦ by
    have h : (fun x : HVec[n] × ℍ[ℝ] ↦ vSc x.1 x.2 i) = fun x ↦ x.1 i * x.2 :=
      funext fun x ↦ vecScale_apply x.1 x.2 i
    rw [h]
    exact ((continuous_apply i).comp continuous_fst).mul continuous_snd

private lemma continuousAt_rawStep_invariants {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hn : 1 ≤ n) {x₀ : X} {f : X → HQuad[n]} (hf : ContinuousAt f x₀)
    (p₀ : DistinctBoundaryQuadruple n) (hpLift : ∀ i, IsLift (cB (p₀.1 i)) (f x₀ i)) :
    ContinuousAt (fun x ↦ rawA (f x)) x₀ ∧
      (0 < rawA (f x₀) → ContinuousAt (fun x ↦ rawT (f x)) x₀) ∧
      (0 < rawT (f x₀) → 0 < rawA (f x₀) → ContinuousAt (fun x ↦ rawTuple (f x)) x₀) := by
  have hf_i : ∀ i : Fin 4, ContinuousAt (fun x ↦ f x i) x₀ :=
    fun i ↦ (continuous_apply i).continuousAt.comp hf
  have hc_hF : ∀ {u v : X → HVec[n]}, ContinuousAt u x₀ → ContinuousAt v x₀ →
      ContinuousAt (fun x ↦ hF (u x) (v x)) x₀ :=
    fun hu hv ↦ (continuous_hermForm n).continuousAt.comp (hu.prodMk hv)
  have hc_vSc : ∀ {u : X → HVec[n]} {q : X → ℍ[ℝ]}, ContinuousAt u x₀ → ContinuousAt q x₀ →
      ContinuousAt (fun x ↦ vSc (u x) (q x)) x₀ :=
    fun hu hq ↦ (continuous_vecScale n).continuousAt.comp (hu.prodMk hq)
  have hne : ∀ i j : Fin 4, i ≠ j → hF (f x₀ i) (f x₀ j) ≠ 0 := fun i j hij ↦
    hermForm_ne_zero_of_ne hn (fun h ↦ p₀.2 hij (coeBoundary_injective n h))
      (hpLift i) (hpLift j)
  have hc_l₂ : ContinuousAt (fun x ↦ stepOneLambda₂ (f x)) x₀ := by
    simp only [stepOneLambda₂_def]
    exact (hc_hF (hf_i 1) (hf_i 0)).inv₀ (hne 1 0 (by decide))
  have hc_l₃ : ContinuousAt (fun x ↦ stepOneLambda₃ (f x)) x₀ := by
    simp only [stepOneLambda₃_def]
    exact ((hc_hF (hf_i 2) (hf_i 1)).inv₀ (hne 2 1 (by decide))).mul (hc_hF (hf_i 0) (hf_i 1))
  have hc_l₄ : ContinuousAt (fun x ↦ stepOneLambda₄ (f x)) x₀ := by
    simp only [stepOneLambda₄_def]
    exact (((hc_hF (hf_i 3) (hf_i 2)).inv₀ (hne 3 2 (by decide))).mul
      (hc_hF (hf_i 1) (hf_i 2))).mul ((hc_hF (hf_i 1) (hf_i 0)).inv₀ (hne 1 0 (by decide)))
  set fw : X → ℍ[ℝ] := fun x ↦ hF (f x 0) (vSc (f x 2) (stepOneLambda₃ (f x)))
  have hc_w : ContinuousAt fw x₀ := hc_hF (hf_i 0) (hc_vSc (hf_i 2) hc_l₃)
  have hw0_ne : fw x₀ ≠ 0 := by
    set g₁₂ := hF (f x₀ 1) (f x₀ 2)
    have hg₁₂ : g₁₂ ≠ 0 := hne 1 2 (by decide)
    have hinv : g₁₂⁻¹ = (‖g₁₂‖ ^ 2)⁻¹ • star g₁₂ := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, ← sq]
    have hw_eq : fw x₀ = (‖g₁₂‖ ^ 2)⁻¹ • hermTriple (f x₀ 0) (f x₀ 1) (f x₀ 2) := by
      dsimp only [fw]
      rw [hermForm_vecScale_right, stepOneLambda₃_def, hermForm_conj_symm (f x₀ 1) (f x₀ 2),
        star_mul, star_inv₀, star_star, show hF (f x₀ 1) (f x₀ 2) = g₁₂ from rfl, hinv,
        hermTriple_def, hermForm_conj_symm (f x₀ 0) (f x₀ 1),
        hermForm_conj_symm (f x₀ 1) (f x₀ 2), show hF (f x₀ 1) (f x₀ 2) = g₁₂ from rfl]
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    have hT_ne := hermTriple_ne_zero hn
      (fun h ↦ p₀.2 (by decide) (coeBoundary_injective n h))
      (fun h ↦ p₀.2 (by decide) (coeBoundary_injective n h))
      (fun h ↦ p₀.2 (by decide) (coeBoundary_injective n h))
      (hpLift 0) (hpLift 1) (hpLift 2)
    rw [hw_eq]
    exact smul_ne_zero (inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg₁₂))).ne' hT_ne
  set fs : X → ℝ := fun x ↦ Real.sqrt ‖fw x‖
  have hc_s : ContinuousAt fs x₀ := Real.continuous_sqrt.continuousAt.comp hc_w.norm
  have hs0_ne : fs x₀ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw0_ne)).ne'
  have hc_re : Continuous (fun q : ℍ[ℝ] ↦ q.re) :=
    (QuaternionAlgebra.reₗ (R := ℝ) (-1) 0 (-1)).continuous_of_finiteDimensional
  have hc_s_q : ContinuousAt (fun x ↦ (fs x : ℍ[ℝ])) x₀ :=
    continuous_ofReal_quat.continuousAt.comp hc_s
  have hc_sinv_q : ContinuousAt (fun x ↦ (((fs x)⁻¹ : ℝ) : ℍ[ℝ])) x₀ :=
    continuous_ofReal_quat.continuousAt.comp (hc_s.inv₀ hs0_ne)
  have hc_m0 : ContinuousAt (fun x ↦ rawStepVec (f x) 0) x₀ := hc_vSc (hf_i 0) hc_sinv_q
  have hc_m1 : ContinuousAt (fun x ↦ rawStepVec (f x) 1) x₀ := hc_vSc (hf_i 1) (hc_l₂.mul hc_s_q)
  have hc_m2 : ContinuousAt (fun x ↦ rawStepVec (f x) 2) x₀ :=
    hc_vSc (hf_i 2) (hc_l₃.mul hc_sinv_q)
  have hc_m3 : ContinuousAt (fun x ↦ rawStepVec (f x) 3) x₀ := hc_vSc (hf_i 3) (hc_l₄.mul hc_s_q)
  have hc_ω₁ : ContinuousAt (fun x ↦ rawOmega₁ (f x)) x₀ := hc_hF hc_m0 hc_m3
  have hc_ω₂ : ContinuousAt (fun x ↦ rawOmega₂ (f x)) x₀ := hc_hF hc_m1 hc_m3
  have hc_ω₃ : ContinuousAt (fun x ↦ rawOmega₃ (f x)) x₀ := hc_hF hc_m0 hc_m2
  have hc_A : ContinuousAt (fun x ↦ rawA (f x)) x₀ :=
    Real.continuous_arccos.continuousAt.comp (hc_re.continuousAt.comp hc_ω₃).neg
  refine ⟨hc_A, fun hA0 ↦ ?_, fun ht0 hA0 ↦ ?_⟩
  · have hA_eq := (rawTuple_recovery hn p₀ hpLift).1
    have hA_le : rawA (f x₀) ≤ Real.pi / 2 := hA_eq ▸ (tauSharp_spec hn p₀.1 p₀.2).1.2
    have hsin_ne : Real.sin (rawA (f x₀)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith [Real.pi_pos, hA_le])).ne'
    have hc_I : ContinuousAt (fun x ↦ rawUnitI (f x)) x₀ :=
      ((Real.continuous_sin.continuousAt.comp hc_A).inv₀ hsin_ne).smul
        (hc_ω₃.neg.sub
          (continuous_ofReal_quat.continuousAt.comp (hc_re.continuousAt.comp hc_ω₃).neg))
    have hc_JP : ContinuousAt (fun x ↦ rawJPart (f x)) x₀ :=
      (hc_ω₁.sub (continuous_ofReal_quat.continuousAt.comp (hc_re.continuousAt.comp hc_ω₁))).add
        ((hc_re.continuousAt.comp (hc_ω₁.mul hc_I)).smul hc_I)
    exact hc_JP.norm
  · have hA_eq := (rawTuple_recovery hn p₀ hpLift).1
    have hA_le : rawA (f x₀) ≤ Real.pi / 2 := hA_eq ▸ (tauSharp_spec hn p₀.1 p₀.2).1.2
    have hsin_ne : Real.sin (rawA (f x₀)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith [Real.pi_pos, hA_le])).ne'
    have hc_I : ContinuousAt (fun x ↦ rawUnitI (f x)) x₀ :=
      ((Real.continuous_sin.continuousAt.comp hc_A).inv₀ hsin_ne).smul
        (hc_ω₃.neg.sub
          (continuous_ofReal_quat.continuousAt.comp (hc_re.continuousAt.comp hc_ω₃).neg))
    have hc_JP : ContinuousAt (fun x ↦ rawJPart (f x)) x₀ :=
      (hc_ω₁.sub (continuous_ofReal_quat.continuousAt.comp (hc_re.continuousAt.comp hc_ω₁))).add
        ((hc_re.continuousAt.comp (hc_ω₁.mul hc_I)).smul hc_I)
    have hc_t : ContinuousAt (fun x ↦ rawT (f x)) x₀ := hc_JP.norm
    have hc_J : ContinuousAt (fun x ↦ (rawT (f x))⁻¹ • rawJPart (f x)) x₀ :=
      (hc_t.inv₀ ht0.ne').smul hc_JP
    have hc_K : ContinuousAt (fun x ↦ rawUnitI (f x) * ((rawT (f x))⁻¹ • rawJPart (f x))) x₀ :=
      hc_I.mul hc_J
    have hc_mkC : Continuous (fun z : ℝ × ℝ ↦ (⟨z.1, z.2⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous
    have hc_c₁ : ContinuousAt (fun x ↦
        (⟨(rawOmega₁ (f x)).re, -(rawOmega₁ (f x) * rawUnitI (f x)).re⟩ : ℂ)) x₀ :=
      hc_mkC.continuousAt.comp ((hc_re.continuousAt.comp hc_ω₁).prodMk
        (hc_re.continuousAt.comp (hc_ω₁.mul hc_I)).neg)
    have hc_c₂ : ContinuousAt (fun x ↦
        (⟨(rawOmega₂ (f x)).re, -(rawOmega₂ (f x) * rawUnitI (f x)).re⟩ : ℂ)) x₀ :=
      hc_mkC.continuousAt.comp ((hc_re.continuousAt.comp hc_ω₂).prodMk
        (hc_re.continuousAt.comp (hc_ω₂.mul hc_I)).neg)
    have hc_c₃ : ContinuousAt (fun x ↦
        (⟨-(rawOmega₂ (f x) * ((rawT (f x))⁻¹ • rawJPart (f x))).re,
          -(rawOmega₂ (f x) * (rawUnitI (f x) * ((rawT (f x))⁻¹ • rawJPart (f x)))).re⟩ : ℂ)) x₀ :=
      hc_mkC.continuousAt.comp
        ((hc_re.continuousAt.comp (hc_ω₂.mul hc_J)).neg.prodMk
          (hc_re.continuousAt.comp (hc_ω₂.mul hc_K)).neg)
    exact hc_c₁.prodMk (hc_c₂.prodMk (hc_c₃.prodMk (hc_t.prodMk hc_A)))

private noncomputable def localChartLift {n : ℕ} (k : Fin 4 → Fin (n + 1))
    (p : DistinctBoundaryQuadruple n) : HQuad[n] :=
  fun i j ↦ TauCeti.QuaternionicProjectiveSpace.ratio (k i) j (p.1 i).val

private lemma isLift_localChartLift {n : ℕ} {k : Fin 4 → Fin (n + 1)}
    {p : DistinctBoundaryQuadruple n}
    (hk : ∀ i, (p.1 i).val ∈ TauCeti.QuaternionicProjectiveSpace.affineOpen (k i)) (i : Fin 4) :
    IsLift (cB (p.1 i)) (localChartLift k p i) := by
  obtain ⟨z, hz⟩ := exists_isLift (cB (p.1 i))
  have hproj : project z hz.ne_zero = (p.1 i).val := by
    simpa only [val_coeBoundary] using hz.project_eq
  have hmem := hk i
  rw [← hproj, TauCeti.QuaternionicProjectiveSpace.mem_affineOpen_iff, ratio_project] at hmem
  have hzk : z (k i) ≠ 0 := fun h0 ↦ hmem (by simp [h0])
  have heq : localChartLift k p i = vSc z (z (k i))⁻¹ := funext fun j ↦ by
    rw [vecScale_apply]
    change TauCeti.QuaternionicProjectiveSpace.ratio (k i) j (p.1 i).val = z j * (z (k i))⁻¹
    rw [← hproj, ratio_project]
  rw [heq]
  exact hz.vecScale (inv_ne_zero hzk)

private lemma exists_open_localChartLift {n : ℕ} (p₀ : DistinctBoundaryQuadruple n) :
    ∃ (k : Fin 4 → Fin (n + 1)) (W : Set (DistinctBoundaryQuadruple n)),
      IsOpen W ∧ p₀ ∈ W ∧
      (∀ p ∈ W, ∀ i, IsLift (cB (p.1 i)) (localChartLift k p i)) ∧
      ContinuousOn (localChartLift k) W := by
  choose k hk using fun i : Fin 4 ↦
    TauCeti.QuaternionicProjectiveSpace.exists_mem_affineOpen (p₀.1 i).val
  set W : Set (DistinctBoundaryQuadruple n) :=
    ⋂ i : Fin 4, { p | (p.1 i).val ∈ TauCeti.QuaternionicProjectiveSpace.affineOpen (k i) }
  have hc_bval : ∀ i : Fin 4, Continuous (fun p : DistinctBoundaryQuadruple n ↦ (p.1 i).val) :=
    fun i ↦ (continuous_induced_dom (t := inferInstance)).comp
      ((continuous_apply i).comp continuous_subtype_val)
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun i ↦
    (TauCeti.QuaternionicProjectiveSpace.isOpen_affineOpen (k i)).preimage (hc_bval i)
  have hp₀ : p₀ ∈ W := Set.mem_iInter.mpr hk
  have hLift : ∀ p ∈ W, ∀ i, IsLift (cB (p.1 i)) (localChartLift k p i) :=
    fun p hp ↦ isLift_localChartLift (Set.mem_iInter.mp hp)
  have hCont : ContinuousOn (localChartLift k) W :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (TauCeti.QuaternionicProjectiveSpace.continuousOn_ratio (k i) j).comp
        (hc_bval i).continuousOn fun p hp ↦ Set.mem_iInter.mp hp i
  exact ⟨k, W, hW_open, hp₀, hLift, hCont⟩

/-- Generic open subset of `ConfigSpace n` (`2 ≤ n`) where `0 < t` and `0 < A`. -/
def genConfigSet {n : ℕ} (hn : 2 ≤ n) : Set (ConfigSpace n) :=
  { x | 0 < (configTauSharp hn x).1.2.2.2.1 ∧ 0 < (configTauSharp hn x).1.2.2.2.2 }

/-- Defining formula for `genConfigSet`. -/
theorem genConfigSet_def {n : ℕ} (hn : 2 ≤ n) :
    genConfigSet hn =
      { x | 0 < (configTauSharp hn x).1.2.2.2.1 ∧ 0 < (configTauSharp hn x).1.2.2.2.2 } := by
  rfl

/-- Membership characterization for `genConfigSet`. -/
@[simp]
theorem mem_genConfigSet_iff {n : ℕ} (hn : 2 ≤ n) (x : ConfigSpace n) :
    x ∈ genConfigSet hn ↔
      0 < (configTauSharp hn x).1.2.2.2.1 ∧ 0 < (configTauSharp hn x).1.2.2.2.2 :=
  Iff.rfl

/-- Generic configuration space `𝓜∘(n)` (`2 ≤ n`) as a subspace of `ConfigSpace n`. -/
abbrev GenConfigSpace {n : ℕ} (hn : 2 ≤ n) : Type := genConfigSet hn

private lemma isOpen_and_continuousOn_preimage_genConfigSet {n : ℕ} (hn : 2 ≤ n) :
    let S : Set (DistinctBoundaryQuadruple n) := (Quotient.mk _) ⁻¹' genConfigSet hn
    IsOpen S ∧ ContinuousOn (fun p ↦ configTauSharp hn ⟦p⟧) S := by
  intro S
  have hn1 : 1 ≤ n := by omega
  have hnhds : ∀ p₀ ∈ S, S ∈ 𝓝 p₀ ∧
      ContinuousAt (fun p : DistinctBoundaryQuadruple n ↦ configTauSharp hn ⟦p⟧) p₀ := by
    intro p₀ ⟨ht₀, hA₀⟩
    obtain ⟨k, W, hW_open, hp₀W, hWLift, hWCont⟩ := exists_open_localChartLift p₀
    have hc_chart : ContinuousAt (localChartLift k) p₀ :=
      hWCont.continuousAt (hW_open.mem_nhds hp₀W)
    obtain ⟨hA_rec₀, ht_rec₀, _⟩ := rawTuple_recovery hn1 p₀ (hWLift p₀ hp₀W)
    rw [coe_configTauSharp_mk] at ht₀ hA₀
    have hrawA₀ : 0 < rawA (localChartLift k p₀) := hA_rec₀.symm ▸ hA₀
    have hrawT₀ : 0 < rawT (localChartLift k p₀) := (ht_rec₀ hA₀).symm ▸ ht₀
    obtain ⟨hc_A, hc_t_imp, hc_tup_imp⟩ :=
      continuousAt_rawStep_invariants hn1 hc_chart p₀ (hWLift p₀ hp₀W)
    have hc_t := hc_t_imp hrawA₀
    have hc_tup := hc_tup_imp hrawT₀ hrawA₀
    have hU_mem : W ∩ { p | 0 < rawA (localChartLift k p) } ∩
        { p | 0 < rawT (localChartLift k p) } ∈ 𝓝 p₀ :=
      Filter.inter_mem (Filter.inter_mem (hW_open.mem_nhds hp₀W)
        (hc_A.eventually (lt_mem_nhds hrawA₀))) (hc_t.eventually (lt_mem_nhds hrawT₀))
    have hU_sub : W ∩ { p | 0 < rawA (localChartLift k p) } ∩
        { p | 0 < rawT (localChartLift k p) } ⊆ S := by
      rintro p ⟨⟨hpW, hpA⟩, hpT⟩
      obtain ⟨hAp, htp, _⟩ := rawTuple_recovery hn1 p (hWLift p hpW)
      have hA_pos : 0 < (tauSharp hn1 p.1 p.2).2.2.2.2 := hAp ▸ hpA
      have ht_pos : 0 < (tauSharp hn1 p.1 p.2).2.2.2.1 := htp hA_pos ▸ hpT
      change 0 < (configTauSharp hn ⟦p⟧).1.2.2.2.1 ∧ 0 < (configTauSharp hn ⟦p⟧).1.2.2.2.2
      rw [coe_configTauSharp_mk]
      exact ⟨ht_pos, hA_pos⟩
    have hS_nhds : S ∈ 𝓝 p₀ := Filter.mem_of_superset hU_mem hU_sub
    have hev : (fun p : DistinctBoundaryQuadruple n ↦ (configTauSharp hn ⟦p⟧).1) =ᶠ[𝓝 p₀]
        fun p ↦ rawTuple (localChartLift k p) := by
      filter_upwards [hU_mem] with p hp
      obtain ⟨ht_pos, hA_pos⟩ := hU_sub hp
      change 0 < (configTauSharp hn ⟦p⟧).1.2.2.2.1 at ht_pos
      change 0 < (configTauSharp hn ⟦p⟧).1.2.2.2.2 at hA_pos
      rw [coe_configTauSharp_mk] at ht_pos hA_pos
      rw [coe_configTauSharp_mk]
      exact ((rawTuple_recovery hn1 p (hWLift p hp.1.1)).2.2 ht_pos hA_pos).symm
    have hc_val : ContinuousAt (fun p : DistinctBoundaryQuadruple n ↦
        (configTauSharp hn ⟦p⟧).1) p₀ := hc_tup.congr hev.symm
    exact ⟨hS_nhds, by rw [Topology.IsInducing.subtypeVal.continuousAt_iff]; exact hc_val⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun p₀ hp₀ ↦ (hnhds p₀ hp₀).1,
    fun p₀ hp₀ ↦ ((hnhds p₀ hp₀).2).continuousWithinAt⟩

/-- `genConfigSet hn` is open in `ConfigSpace n` (`2 ≤ n`). -/
theorem isOpen_genConfigSet {n : ℕ} (hn : 2 ≤ n) : IsOpen (genConfigSet hn) :=
  isOpen_coinduced.mpr (isOpen_and_continuousOn_preimage_genConfigSet hn).1

/-- `configTauSharp hn` is continuous on the open generic stratum `genConfigSet hn` (`2 ≤ n`). -/
theorem continuousOn_configTauSharp_genConfigSet {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (configTauSharp hn) (genConfigSet hn) := by
  obtain ⟨hS_open, hS_cont⟩ := isOpen_and_continuousOn_preimage_genConfigSet hn
  rw [continuousOn_iff_continuous_domRestrict, continuous_def]
  intro U hU
  have hW_open : IsOpen (genConfigSet hn ∩ configTauSharp hn ⁻¹' U) :=
    isOpen_coinduced.mpr (hS_cont.isOpen_inter_preimage hS_open hU)
  convert hW_open.preimage continuous_subtype_val using 1
  ext x; simp

/-- **Generic moduli homeomorphism (`2 ≤ n`)**: the generic configuration space `GenConfigSpace hn`
(`0 < t ∧ 0 < A`) is homeomorphic to `genModuliSet n`. -/
noncomputable def genConfigHomeomorph {n : ℕ} (hn : 2 ≤ n) :
    GenConfigSpace hn ≃ₜ genModuliSet n where
  toFun x := ⟨(configTauSharp hn x.1).1,
    ((mem_genModuliSet_iff n _ _ _ _ _).mpr
      ⟨sharpModuliSet_subset_rawModuliSet n (configTauSharp hn x.1).2, x.2⟩)⟩
  invFun y := ⟨moduliToConfig hn ⟨y.1, genModuliSet_subset_rawModuliSet n y.2⟩, by
    have h := configTauSharp_moduliToConfig hn ⟨y.1, genModuliSet_subset_sharpModuliSet n y.2⟩
    rw [mem_genConfigSet_iff, show moduliToConfig hn ⟨y.1, genModuliSet_subset_rawModuliSet n y.2⟩ =
      moduliToConfig hn ⟨y.1, sharpModuliSet_subset_rawModuliSet n
        (genModuliSet_subset_sharpModuliSet n y.2)⟩ from rfl, h]
    exact ((mem_genModuliSet_iff n _ _ _ _ _).mp y.2).2⟩
  left_inv x := Subtype.ext (moduliToConfig_configTauSharp hn x.1)
  right_inv y := by
    apply Subtype.ext
    have h := congrArg (Subtype.val : sharpModuliSet n → _)
      (configTauSharp_moduliToConfig hn ⟨y.1, genModuliSet_subset_sharpModuliSet n y.2⟩)
    exact h
  continuous_toFun := by
    have hcont : Continuous ((genConfigSet hn).domRestrict (configTauSharp hn)) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_configTauSharp_genConfigSet hn)
    exact Continuous.subtype_mk (continuous_subtype_val.comp hcont) _
  continuous_invFun := by
    have hincl : Continuous (fun y : genModuliSet n ↦
        (⟨y.1, genModuliSet_subset_rawModuliSet n y.2⟩ : rawModuliSet n)) :=
      Continuous.subtype_mk continuous_subtype_val _
    exact Continuous.subtype_mk ((continuous_moduliToConfig hn).comp hincl) _

/-- `GenConfigSpace hn` is nonempty for every `n ≥ 2`. -/
theorem nonempty_genConfigSpace {n : ℕ} (hn : 2 ≤ n) : Nonempty (GenConfigSpace hn) := by
  obtain ⟨y, hy⟩ := nonempty_genModuliSet n
  exact ⟨(genConfigHomeomorph hn).symm ⟨y, hy⟩⟩

/-! #### Discontinuity of `configTauSharp` at `t = 0` -/

private noncomputable def jumpX (s : ℝ) : ℝ :=
  2 + Real.sqrt (3 / 4 - s ^ 2 - Real.sqrt 3 / 2 * s)

private lemma jumpRad_nonneg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ 3 / 4 - s ^ 2 - Real.sqrt 3 / 2 * s := by
  have hsq3 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  nlinarith [hs.1, hs.2]

private lemma jumpPath_mem_rawModuliSet (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((jumpX s : ℂ), (-2 : ℂ), Complex.I / 2, s, Real.pi / 3) ∈ rawModuliSet n := by
  have hrad := jumpRad_nonneg hs
  have hx_ge : 2 ≤ jumpX s := by
    dsimp only [jumpX]; linarith [Real.sqrt_nonneg (3 / 4 - s ^ 2 - Real.sqrt 3 / 2 * s)]
  have hx_sq : (jumpX s - 2) ^ 2 = 3 / 4 - s ^ 2 - Real.sqrt 3 / 2 * s := by
    dsimp only [jumpX]; rw [add_sub_cancel_left, Real.sq_sqrt hrad]
  have hD : gramDiscriminant (jumpX s : ℂ) (-2) (Complex.I / 2) s (Real.pi / 3) = 0 := by
    rw [gramDiscriminant_eq_quat, gramDiscriminantQuat_eq_norm_sq_add,
      re_κ₁OfCoord_mul_star_κOfComplex, Real.cos_pi_div_three]
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have hsin : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub,
      QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, re_κ₁OfCoord, imI_κ₁OfCoord, imJ_κ₁OfCoord, imK_κ₁OfCoord,
      re_κOfComplex, imI_κOfComplex, imJ_κOfComplex, imK_κOfComplex, re_expIQuat, imI_expIQuat,
      imJ_expIQuat, imK_expIQuat, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, hsin]
    norm_num
    ring_nf
    rw [hsq3]
    linear_combination hx_sq
  rw [mem_rawModuliSet_iff, hD]
  have hpi := Real.pi_pos
  have hc₁_ne : ‖(jumpX s : ℂ)‖ ^ 2 + s ^ 2 ≠ 0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith
  have hc₂_ne : ‖(-2 : ℂ)‖ ^ 2 + ‖Complex.I / 2‖ ^ 2 ≠ 0 := by norm_num
  refine ⟨⟨by linarith, by linarith⟩, ?_, by norm_num, hs.1, hc₁_ne, hc₂_ne, by split_ifs <;> rfl⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.re_ofNat, Complex.div_ofNat_re,
    Complex.I_re]
  nlinarith

/-- **Discontinuity of `configTauSharp` into `ℂ × ℂ × ℂ × ℝ × ℝ` (`2 ≤ n`)**: as `t → 0⁺` with
`A = π / 3`, the `c₃` coordinate jumps from `i / 2` to `1 / 2`. -/
theorem not_continuous_val_configTauSharp {n : ℕ} (hn : 2 ≤ n) :
    ¬ Continuous (fun x : ConfigSpace n ↦ (configTauSharp hn x : ℂ × ℂ × ℂ × ℝ × ℝ)) := by
  intro hcont
  set pathRaw : Set.Icc (0 : ℝ) (1 / 2) → rawModuliSet n :=
    fun s ↦ ⟨((jumpX s.1 : ℂ), (-2 : ℂ), Complex.I / 2, s.1, Real.pi / 3),
      jumpPath_mem_rawModuliSet n s.2⟩
  have hc_jumpX : Continuous jumpX := by
    unfold jumpX; fun_prop
  have hc_pathRaw : Continuous pathRaw := Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (hc_jumpX.comp continuous_subtype_val)).prodMk
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_subtype_val.prodMk continuous_const)))) _
  set f : Set.Icc (0 : ℝ) (1 / 2) → ℝ := fun s ↦
    ((configTauSharp hn (moduliToConfig hn (pathRaw s))).1.2.2.1).re
  have hc_f : Continuous f :=
    Complex.continuous_re.comp
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hcont))).comp
        ((continuous_moduliToConfig hn).comp hc_pathRaw))
  have hf_pos : ∀ {s : Set.Icc (0 : ℝ) (1 / 2)}, 0 < s.1 → f s = 0 := by
    intro s hs_pos
    have hgen : (pathRaw s).1 ∈ genModuliSet n :=
      (mem_genModuliSet_iff n _ _ _ _ _).mpr ⟨(pathRaw s).2, hs_pos, by positivity⟩
    have hsharp := genModuliSet_subset_sharpModuliSet n hgen
    have heq := configTauSharp_moduliToConfig hn ⟨(pathRaw s).1, hsharp⟩
    have hval : (configTauSharp hn (moduliToConfig hn (pathRaw s))).1 = (pathRaw s).1 :=
      congrArg Subtype.val heq
    change ((configTauSharp hn (moduliToConfig hn (pathRaw s))).1.2.2.1).re = 0
    rw [hval]; simp [pathRaw]
  have hf_zero : f ⟨0, ⟨le_rfl, by norm_num⟩⟩ = 1 / 2 := by
    have hn1 : 1 ≤ n := by omega
    set s₀ : Set.Icc (0 : ℝ) (1 / 2) := ⟨0, ⟨le_rfl, by norm_num⟩⟩
    obtain ⟨P, nVec, hLP, hGP, hP_eq⟩ := exists_polarQuadruple_of_rawModuliSet hn (pathRaw s₀)
    let uq : ℍ[ℝ] := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0, 0⟩
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu_mem : uq ∈ unitary ℍ[ℝ] := by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']
      simp only [uq]; linear_combination hsq2 / 2
    let u : unitary ℍ[ℝ] := ⟨uq, hu_mem⟩
    have hA_mem : Real.pi / 3 ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hconj_uq : ∀ x : ℍ[ℝ], star uq * x * uq = ⟨x.re, x.imI, x.imK, -x.imJ⟩ := fun x ↦
      qext
        (by simp only [uq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
              QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, Quaternion.re_star,
              Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star];
            linear_combination x.re * hsq2 / 2)
        (by simp only [uq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
              QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, Quaternion.re_star,
              Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star];
            linear_combination x.imI * hsq2 / 2)
        (by simp only [uq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
              QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, Quaternion.re_star,
              Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star];
            linear_combination x.imK * hsq2 / 2)
        (by simp only [uq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
              QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, Quaternion.re_star,
              Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star];
            linear_combination -x.imJ * hsq2 / 2)
    have huA : star uq * expIQuat (Real.pi / 3) * uq = expIQuat (Real.pi / 3) := by
      rw [hconj_uq]; exact qext rfl rfl (by simp) (by simp)
    have hu1 : star uq * κ₁OfCoord (jumpX 0 : ℂ) 0 * uq = κ₁OfCoord (jumpX 0 : ℂ) 0 := by
      rw [hconj_uq]; exact qext rfl rfl (by simp) (by simp)
    have hu2 : star uq * κOfComplex (-2) (Complex.I / 2) * uq = κOfComplex (-2) (1 / 2) := by
      rw [hconj_uq]; exact qext (by simp) (by simp) (by simp) (by simp)
    have hEq : IsGramEquiv (gramMatrix nVec)
        (mGM (κ₁OfCoord (jumpX 0 : ℂ) 0) (κOfComplex (-2) (1 / 2)) (Real.pi / 3)) := by
      rw [hGP]
      exact (isGramEquiv_def _ _).mpr ((exists_diag_conj_modelGramMatrix_iff hA_mem hA_mem).mpr
        ⟨rfl, u, huA, hu1, hu2⟩)
    have hs_cond : sharpModuliCond (jumpX 0 : ℂ) (-2) (1 / 2) 0 (Real.pi / 3) :=
      (sharpModuliCond_def _ _ _ _ _).mpr
        ⟨(sigmaNormCond_def _ _).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
          fun h0 ↦ absurd h0 (by positivity)⟩
    have htau := eq_tauSharp_of_sharpModuliCond hn1 P.2 hLP hA_mem le_rfl hs_cond hEq
    change ((configTauSharp hn (moduliToConfig hn (pathRaw s₀))).1.2.2.1).re = 1 / 2
    rw [← hP_eq, coe_configTauSharp_mk, ← htau]; norm_num
  set seq : ℕ → Set.Icc (0 : ℝ) (1 / 2) := fun m ↦
    ⟨1 / ((m : ℝ) + 2), ⟨by positivity, by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 ⟨0, ⟨le_rfl, by norm_num⟩⟩) := by
    rw [tendsto_subtype_rng]
    have hshift : (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) =
        fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + 1) := funext fun m ↦ by push_cast; ring
    change Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0)
    rw [hshift]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hf_tendsto : Tendsto (f ∘ seq) atTop (𝓝 (1 / 2)) := by
    simpa only [hf_zero] using (hc_f.tendsto _).comp hseq_tendsto
  have hf_const : f ∘ seq = fun _ ↦ (0 : ℝ) := funext fun m ↦ hf_pos (by dsimp [seq]; positivity)
  rw [hf_const] at hf_tendsto
  have h01 : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hf_tendsto
  norm_num at h01

/-- **Discontinuity of `configTauSharp` (`2 ≤ n`)**: `configTauSharp hn : ConfigSpace n →
sharpModuliSet n` is not globally continuous. -/
theorem not_continuous_configTauSharp {n : ℕ} (hn : 2 ≤ n) :
    ¬ Continuous (configTauSharp hn) :=
  fun hc ↦ not_continuous_val_configTauSharp hn (continuous_subtype_val.comp hc)

end Papers.arxiv_1505_01240
