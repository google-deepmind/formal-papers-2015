module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, Dorin Popescu, "A method to
   compute the General Neron Desingularization in the frame of one dimensional local domains",
   arXiv:1508.05511 (v2), https://arxiv.org/abs/1508.05511. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_1508_05511.ExampleKernels
public import Papers.arxiv_1508_05511.Examples

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_1508_05511.Computations
import Papers.arxiv_1508_05511.Defs

/-!
# Section 3 Worked Smooth Models `C` and `D`: `ex 14` and `ex 4'.2` (`arXiv:1508.05511` `v1`)

Formalizes the general Section 3 base-change factorization helpers and the Section 3 constructions
of `C`, `D`, smoothness over `Ā` and `A`, tensor identifications `C ≃ₐ[Ā] Ā ⊗[A] D`, polynomial
lift approximations `y'`, and `v̄` factorizations for Examples 16 and 17
(`main.tex:406-464`):

* `sec3QuotBarEquiv`, `sec3InducedBarFactorization`: general base-change equivalence
  `Ā[U] / J̄ ≃ₐ[Ā] Ā ⊗[A] (A[U] / J)` and factorization of `v̄ : Ā ⊗[A] B →ₐ[Ā] Ā'`.
* `ex14D`, `ex14C`, `ex14D_isStandardSmooth`, `ex14_ideal_eq_local`, `ex14_factorization`
  (`main.tex:406-434`).
* `ex4'2D`, `ex4'2C`, `ex4'2D_isStandardSmooth`, `ex4'2_ideal_eq_local`, `ex4'2_factorization`
  (`main.tex:436-464`).

## Formalization notes

None (see `Section3Ex15Ex16.lean` for `main.tex:495`).
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial IsLocalRing
open scoped TensorProduct

section GeneralSection3Helpers

/-- Canonical algebra equivalence `R[X] / ⊥ ≃ₐ[R] R[X]`. -/
@[expose] noncomputable def quotientBotAlgEquiv (R : Type*) [CommRing R] {m : ℕ} :
    (MvPolynomial (Fin m) R ⧸ (⊥ : Ideal (MvPolynomial (Fin m) R))) ≃ₐ[R]
      MvPolynomial (Fin m) R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ ⊥ (AlgHom.id R _) fun _ hp ↦ hp)
    (Ideal.Quotient.mkₐ R ⊥)
    rfl
    (Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun _ ↦ rfl))

/-- Base-change isomorphism `(A/I_A)[U] / J̄ ≃ₐ[A/I_A] (A/I_A) ⊗[A] (A[U]/J)` (`main.tex:395`). -/
noncomputable def sec3QuotBarEquiv {A : Type*} [CommRing A] (I_A : Ideal A) {m : ℕ}
    (J : Ideal (MvPolynomial (Fin m) A)) :
    (MvPolynomial (Fin m) (A ⧸ I_A) ⧸
        J.map (MvPolynomial.map (Ideal.Quotient.mk I_A))) ≃ₐ[A ⧸ I_A]
      ((A ⧸ I_A) ⊗[A] (MvPolynomial (Fin m) A ⧸ J)) := by
  let Ā := A ⧸ I_A
  let mkĀ : A →+* Ā := Ideal.Quotient.mk I_A
  let D := MvPolynomial (Fin m) A ⧸ J
  let J_bar : Ideal (MvPolynomial (Fin m) Ā) := J.map (MvPolynomial.map mkĀ)
  let C_alg := MvPolynomial (Fin m) Ā ⧸ J_bar
  let φ₀ : MvPolynomial (Fin m) Ā →ₐ[Ā] Ā ⊗[A] D :=
    aeval fun j : Fin m ↦ (1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk J (X j)
  have hcomp : φ₀.toRingHom.comp (MvPolynomial.map mkĀ) =
      (Algebra.TensorProduct.includeRight (R := A) (A := Ā) (B := D)).toRingHom.comp
        (Ideal.Quotient.mkₐ A J).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun j ↦ ?_
    · dsimp only [φ₀]
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C,
        aeval_C]
      change algebraMap Ā (Ā ⊗[A] D) (mkĀ a) = (1 : Ā) ⊗ₜ[A] algebraMap A D a
      rw [Algebra.TensorProduct.algebraMap_apply,
        show mkĀ a = a • (1 : Ā) from by rw [Algebra.smul_def, mul_one]; rfl,
        Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_X,
        φ₀, aeval_X, Algebra.TensorProduct.includeRight_apply, Ideal.Quotient.mkₐ_eq_mk]
  have hker_φ : ∀ p ∈ J_bar, φ₀ p = 0 := by
    have hle : J_bar ≤ RingHom.ker φ₀.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]; intro p hp
      change φ₀.toRingHom (MvPolynomial.map mkĀ p) = 0
      have h1 := RingHom.congr_fun hcomp p
      change φ₀.toRingHom (MvPolynomial.map mkĀ p) = (1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk J p at h1
      rw [h1, Ideal.Quotient.eq_zero_iff_mem.mpr hp, TensorProduct.tmul_zero]
    exact fun p hp ↦ hle hp
  let Φ : C_alg →ₐ[Ā] Ā ⊗[A] D := Ideal.Quotient.liftₐ J_bar φ₀ hker_φ
  let fĀ : Ā →ₐ[A] C_alg :=
    { toRingHom := algebraMap Ā C_alg
      commutes' := fun a ↦ by
        change algebraMap Ā C_alg (mkĀ a) = algebraMap A C_alg a
        rw [IsScalarTower.algebraMap_apply A Ā C_alg]; rfl }
  let ψD₀ : MvPolynomial (Fin m) A →ₐ[A] C_alg :=
    { toRingHom := (Ideal.Quotient.mk J_bar).comp (MvPolynomial.map mkĀ)
      commutes' := fun a ↦ by
        change Ideal.Quotient.mk J_bar (MvPolynomial.map mkĀ (C a)) = algebraMap A C_alg a
        rw [MvPolynomial.map_C]
        change algebraMap (MvPolynomial (Fin m) Ā) C_alg
          (algebraMap Ā (MvPolynomial (Fin m) Ā) (algebraMap A Ā a)) = algebraMap A C_alg a
        rw [← IsScalarTower.algebraMap_apply Ā (MvPolynomial (Fin m) Ā) C_alg,
          ← IsScalarTower.algebraMap_apply A Ā C_alg] }
  have hker_D : ∀ p ∈ J, ψD₀ p = 0 := fun p hp ↦ by
    change Ideal.Quotient.mk J_bar (MvPolynomial.map mkĀ p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
  let ψD : D →ₐ[A] C_alg := Ideal.Quotient.liftₐ J ψD₀ hker_D
  let ΨA : Ā ⊗[A] D →ₐ[A] C_alg :=
    Algebra.TensorProduct.lift fĀ ψD fun _ _ ↦ Commute.all _ _
  let Ψ : Ā ⊗[A] D →ₐ[Ā] C_alg :=
    { toRingHom := ΨA.toRingHom
      commutes' := fun r ↦ by
        change ΨA (r ⊗ₜ[A] 1) = algebraMap Ā C_alg r
        dsimp only [ΨA]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl }
  refine AlgEquiv.ofAlgHom Φ Ψ ?_ ?_
  · refine AlgHom.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul r d =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) d
      have hpr : Ψ (r ⊗ₜ[A] Ideal.Quotient.mk J p) =
          algebraMap Ā C_alg r * Ideal.Quotient.mk J_bar (MvPolynomial.map mkĀ p) := by
        change ΨA (r ⊗ₜ[A] Ideal.Quotient.mk J p) = _
        dsimp only [ΨA]; rw [Algebra.TensorProduct.lift_tmul]; rfl
      have hΦ1 : Φ (Ideal.Quotient.mk J_bar (MvPolynomial.map mkĀ p)) =
          (1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk J p := by
        change φ₀ (MvPolynomial.map mkĀ p) = _; exact RingHom.congr_fun hcomp p
      change Φ (Ψ (r ⊗ₜ[A] Ideal.Quotient.mk J p)) = r ⊗ₜ[A] Ideal.Quotient.mk J p
      rw [hpr, map_mul, Φ.commutes, hΦ1, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    | add x y hx hy => simp [map_add, hx, hy]
  · refine Ideal.Quotient.algHom_ext Ā (MvPolynomial.algHom_ext fun j ↦ ?_)
    change Ψ (Φ (Ideal.Quotient.mk J_bar (X j))) = Ideal.Quotient.mk J_bar (X j)
    have hΦX : Φ (Ideal.Quotient.mk J_bar (X j)) = (1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk J (X j) := by
      change φ₀ (X j) = _; simp [φ₀]
    rw [hΦX]
    change ΨA ((1 : Ā) ⊗ₜ[A] Ideal.Quotient.mk J (X j)) = Ideal.Quotient.mk J_bar (X j)
    dsimp only [ΨA]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change Ideal.Quotient.mk J_bar (MvPolynomial.map mkĀ (X j)) = _
    rw [MvPolynomial.map_X]

/-- `sec3QuotBarEquiv` maps `mk (X j)` to `1 ⊗ₜ mk (X j)`. -/
theorem sec3QuotBarEquiv_mk_X {A : Type*} [CommRing A] (I_A : Ideal A) {m : ℕ}
    (J : Ideal (MvPolynomial (Fin m) A)) (j : Fin m) :
    sec3QuotBarEquiv I_A J (Ideal.Quotient.mk _ (X j)) =
      (1 : A ⧸ I_A) ⊗ₜ[A] Ideal.Quotient.mk J (X j) := by
  change (aeval fun k : Fin m ↦ (1 : A ⧸ I_A) ⊗ₜ[A] Ideal.Quotient.mk J (X k)) (X j) = _
  simp

/-- Base-changed `C` is standard smooth over `Ā` whenever `D` is standard smooth over `A`. -/
theorem sec3QuotBarEquiv_isStandardSmooth {A : Type*} [CommRing A] (I_A : Ideal A) {m : ℕ}
    (J : Ideal (MvPolynomial (Fin m) A))
    (hD : Algebra.IsStandardSmooth A (MvPolynomial (Fin m) A ⧸ J)) :
    Algebra.IsStandardSmooth (A ⧸ I_A)
      (MvPolynomial (Fin m) (A ⧸ I_A) ⧸
        J.map (MvPolynomial.map (Ideal.Quotient.mk I_A))) :=
  Algebra.IsStandardSmooth.of_algEquiv (R := A ⧸ I_A) (sec3QuotBarEquiv I_A J).symm

/-- Given `D = A[U]/J` standard smooth over `A`, `y' : Fin n → D` with `I_B(y') ⊆ d³ D`, and
`w : D →ₐ[A] A'` agreeing with `v : B →ₐ[A] A'` modulo `d³ A'`, `C ≃ₐ[Ā] Ā ⊗[A] D` is smooth
over `Ā` and `v̄` factors through both `C` and `Ā ⊗[A] D`. -/
theorem sec3InducedBarFactorization {A : Type*} [CommRing A] {A' : Type*} [CommRing A']
    [Algebra A A'] (d_cube : A) {n m : ℕ}
    (I_B : Ideal (MvPolynomial (Fin n) A)) (J : Ideal (MvPolynomial (Fin m) A))
    (hD : Algebra.IsStandardSmooth A (MvPolynomial (Fin m) A ⧸ J))
    (v : (MvPolynomial (Fin n) A ⧸ I_B) →ₐ[A] A')
    (w : (MvPolynomial (Fin m) A ⧸ J) →ₐ[A] A')
    (y' : Fin n → MvPolynomial (Fin m) A ⧸ J)
    (hIy : ∀ p ∈ I_B, eval y' (MvPolynomial.map (algebraMap A _) p) ∈
      Ideal.span {algebraMap A _ d_cube})
    (hvw : ∀ j : Fin n, v (Ideal.Quotient.mk I_B (X j)) - w (y' j) ∈
      Ideal.span {algebraMap A A' d_cube}) :
    let I_A : Ideal A := Ideal.span {d_cube}
    let Ā := A ⧸ I_A
    let mkĀ : A →+* Ā := Ideal.Quotient.mk I_A
    let Ā' := A' ⧸ Ideal.span {algebraMap A A' d_cube}
    let mkĀ' : A' →+* Ā' := Ideal.Quotient.mk (Ideal.span {algebraMap A A' d_cube})
    let φĀ : Ā →+* Ā' := Ideal.Quotient.lift I_A (mkĀ'.comp (algebraMap A A')) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkĀ' (algebraMap A A' (d_cube * r)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let _ : Algebra Ā Ā' := φĀ.toAlgebra
    let B_bar := MvPolynomial (Fin n) Ā ⧸ I_B.map (MvPolynomial.map mkĀ)
    let C_alg := MvPolynomial (Fin m) Ā ⧸ J.map (MvPolynomial.map mkĀ)
    let v_bar : B_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
      (aeval fun j ↦ mkĀ' (v (Ideal.Quotient.mk I_B (X j)))) (by
        intro p hp
        have hker : I_B.map (MvPolynomial.map mkĀ) ≤ RingHom.ker
            (aeval (fun j ↦ mkĀ' (v (Ideal.Quotient.mk I_B (X j)))) :
              MvPolynomial (Fin n) Ā →ₐ[Ā] Ā').toRingHom := by
          rw [Ideal.map_le_iff_le_comap]; intro q hq
          have hev : ∀ r : MvPolynomial (Fin n) A,
              (aeval (fun j ↦ mkĀ' (v (Ideal.Quotient.mk I_B (X j)))) :
                MvPolynomial (Fin n) Ā →ₐ[Ā] Ā') (MvPolynomial.map mkĀ r) =
                mkĀ' (v (Ideal.Quotient.mk I_B r)) := fun r ↦ by
            induction r using MvPolynomial.induction_on with
            | C a =>
              simp only [MvPolynomial.map_C, aeval_C]
              have hc : Ideal.Quotient.mk I_B (C a) = algebraMap A _ a := rfl
              rw [hc, v.commutes]; rfl
            | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, map_add]
            | mul_X _ j ha =>
              rw [map_mul, map_mul, ha, MvPolynomial.map_X, aeval_X, map_mul, map_mul, map_mul]
          change (aeval (fun j ↦ mkĀ' (v (Ideal.Quotient.mk I_B (X j)))) :
            MvPolynomial (Fin n) Ā →ₐ[Ā] Ā') (MvPolynomial.map mkĀ q) = 0
          rw [hev q, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero, map_zero]
        exact hker hp)
    Algebra.IsStandardSmooth Ā C_alg ∧
      Nonempty (C_alg ≃ₐ[Ā] (Ā ⊗[A] (MvPolynomial (Fin m) A ⧸ J))) ∧
      Nonempty (B_bar ≃ₐ[Ā] (Ā ⊗[A] (MvPolynomial (Fin n) A ⧸ I_B))) ∧
      ∃ (f : B_bar →ₐ[Ā] C_alg) (w_bar : C_alg →ₐ[Ā] Ā'), w_bar.comp f = v_bar := by
  intro I_A Ā mkĀ Ā' mkĀ' φĀ _ B_bar C_alg v_bar
  let D := MvPolynomial (Fin m) A ⧸ J
  let qD : D →+* C_alg := (sec3QuotBarEquiv I_A J).symm.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := A) (A := Ā) (B := D)).toRingHom
  have hqD_alg : ∀ a : A, qD (algebraMap A D a) = algebraMap Ā C_alg (mkĀ a) := fun a ↦ by
    change (sec3QuotBarEquiv I_A J).symm ((1 : Ā) ⊗ₜ[A] algebraMap A D a) = _
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change (sec3QuotBarEquiv I_A J).symm (algebraMap Ā (Ā ⊗[A] D) (mkĀ a)) = _
    exact (sec3QuotBarEquiv I_A J).symm.commutes (mkĀ a)
  let f₀ : MvPolynomial (Fin n) Ā →ₐ[Ā] C_alg := aeval fun j ↦ qD (y' j)
  have hf₀_comp : ∀ p : MvPolynomial (Fin n) A,
      f₀ (MvPolynomial.map mkĀ p) = qD (eval y' (MvPolynomial.map (algebraMap A D) p)) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [map_C, aeval_C, f₀, eval_C]
      exact (hqD_alg a).symm
    | add _ _ ha hb => simp [map_add, ha, hb]
    | mul_X _ j ha => simp [f₀, ha]
  have hf₀_ker : ∀ p ∈ I_B.map (MvPolynomial.map mkĀ), f₀ p = 0 := by
    have hle : I_B.map (MvPolynomial.map mkĀ) ≤ RingHom.ker f₀.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]; intro p hp
      change f₀ (MvPolynomial.map mkĀ p) = 0
      rw [hf₀_comp p]
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hIy p hp)
      rw [hr, map_mul, hqD_alg,
        show mkĀ d_cube = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
        map_zero, zero_mul]
    exact fun p hp ↦ hle hp
  let f : B_bar →ₐ[Ā] C_alg := Ideal.Quotient.liftₐ _ f₀ hf₀_ker
  let eqC := sec3QuotBarEquiv I_A J
  let wD_bar : D →+* Ā' := mkĀ'.comp w.toRingHom
  let toA_bar : Ā →ₐ[A] Ā' := { toRingHom := φĀ, commutes' := fun _ ↦ rfl }
  let toA_D : D →ₐ[A] Ā' :=
    { toRingHom := wD_bar
      commutes' := fun a ↦ by
        change mkĀ' (w (algebraMap A D a)) = algebraMap A Ā' a
        rw [w.commutes]
        exact (IsScalarTower.algebraMap_apply A A' Ā' a).symm }
  let w_tensA : Ā ⊗[A] D →ₐ[A] Ā' :=
    Algebra.TensorProduct.lift toA_bar toA_D fun _ _ ↦ Commute.all _ _
  let w_tens : Ā ⊗[A] D →ₐ[Ā] Ā' :=
    { toRingHom := w_tensA.toRingHom
      commutes' := fun r ↦ by
        change w_tensA (r ⊗ₜ[A] 1) = algebraMap Ā Ā' r
        dsimp only [w_tensA]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl }
  let w_bar : C_alg →ₐ[Ā] Ā' := w_tens.comp eqC.toAlgHom
  refine ⟨sec3QuotBarEquiv_isStandardSmooth I_A J hD, ⟨eqC⟩, ⟨sec3QuotBarEquiv I_A I_B⟩,
    f, w_bar, ?_⟩
  refine Ideal.Quotient.algHom_ext Ā (MvPolynomial.algHom_ext fun j ↦ ?_)
  have hf_X : f (Ideal.Quotient.mk _ (X j)) = qD (y' j) := by
    change f₀ (X j) = _; simp [f₀]
  have hv_X : v_bar (Ideal.Quotient.mk _ (X j)) = mkĀ' (v (Ideal.Quotient.mk I_B (X j))) := by
    change (aeval fun k ↦ mkĀ' (v (Ideal.Quotient.mk I_B (X k))) :
      MvPolynomial (Fin n) Ā →ₐ[Ā] Ā') (X j) = _
    rw [aeval_X]
  change w_tens (eqC (f (Ideal.Quotient.mk _ (X j)))) = v_bar (Ideal.Quotient.mk _ (X j))
  rw [hf_X, hv_X]
  have heq_y : eqC (qD (y' j)) = (1 : Ā) ⊗ₜ[A] y' j :=
    eqC.apply_symm_apply ((1 : Ā) ⊗ₜ[A] y' j)
  rw [heq_y]
  have hw_val : w_tens ((1 : Ā) ⊗ₜ[A] y' j) = mkĀ' (w (y' j)) := by
    change w_tensA ((1 : Ā) ⊗ₜ[A] y' j) = _
    dsimp only [w_tensA]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  rw [hw_val, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact hvw j

end GeneralSection3Helpers

section Ex14

/-- Defining ideal `(3a₁a + 2a₃ + 1, a₃² + a₃ + 1)` of `ex14D` (`main.tex:431`). -/
@[expose] noncomputable def ex14DIdeal : Ideal (MvPolynomial (Fin 3) cuspLocalRing) :=
  Ideal.span {3 * X 0 * X 2 + 2 * X 1 + 1, X 1 ^ 2 + X 1 + 1}

/-- Smooth model `D₁₄ = A[a₁, a₃, a] / (3a₁a + 2a₃ + 1, a₃² + a₃ + 1)` (`main.tex:431`). -/
@[expose] noncomputable def ex14D : Type :=
  MvPolynomial (Fin 3) cuspLocalRing ⧸ ex14DIdeal

/-- Commutative ring structure on `ex14D`. -/
noncomputable instance instCommRingEx14D : CommRing ex14D :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex14DIdeal))

/-- `cuspLocalRing`-algebra structure on `ex14D`. -/
noncomputable instance instAlgebraCuspLocalEx14D : Algebra cuspLocalRing ex14D :=
  inferInstanceAs (Algebra cuspLocalRing (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex14DIdeal))

/-- Quotient algebra `C₁₄ = Ā[a₁, a₃, a] / (3a₁a + 2a₃ + 1, a₃² + a₃ + 1)` (`main.tex:431`). -/
@[expose] noncomputable def ex14C : Type :=
  MvPolynomial (Fin 3) (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 6}) ⧸
    ex14DIdeal.map (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {cuspLocalX2 ^ 6})))

/-- Commutative ring structure on `ex14C`. -/
noncomputable instance instCommRingEx14C : CommRing ex14C :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3)
      (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 6}) ⧸
    ex14DIdeal.map (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {cuspLocalX2 ^ 6})))))

/-- `Ā₁₄`-algebra structure on `ex14C`. -/
noncomputable instance instAlgebraBarEx14C :
    Algebra (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 6}) ex14C :=
  inferInstanceAs (Algebra (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 6})
    (MvPolynomial (Fin 3) (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 6}) ⧸
      ex14DIdeal.map (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {cuspLocalX2 ^ 6})))))

/-- `ex14D` is standard smooth over `cuspLocalRing` (`main.tex:431`). -/
theorem ex14D_isStandardSmooth : Algebra.IsStandardSmooth cuspLocalRing ex14D := by
  let f : Fin 2 → ex14DIdeal :=
    ![⟨3 * X 0 * X 2 + 2 * X 1 + 1, Ideal.subset_span (Or.inl rfl)⟩,
      ⟨X 1 ^ 2 + X 1 + 1, Ideal.subset_span (Or.inr rfl)⟩]
  let σ : Fin 2 ↪ Fin 3 := ⟨![0, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hN : (1 : MvPolynomial (Fin 3) cuspLocalRing) ∈
      (Ideal.span (Set.range fun i ↦ (f i).1)).colon ex14DIdeal := by
    have hsp : Ideal.span (Set.range fun i ↦ (f i).1) = ex14DIdeal := le_antisymm
      (Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ (f i).2)
      (Ideal.span_le.mpr <| Set.insert_subset_iff.mpr
        ⟨Ideal.subset_span ⟨0, rfl⟩, Set.singleton_subset_iff.mpr <| Ideal.subset_span ⟨1, rfl⟩⟩)
    rw [Submodule.mem_colon, hsp]; intro p hp; simpa using hp
  let q₁ : ex14D := Ideal.Quotient.mk ex14DIdeal (3 * X 0 * X 2 + 2 * X 1 + 1)
  let q₂ : ex14D := Ideal.Quotient.mk ex14DIdeal (X 1 ^ 2 + X 1 + 1)
  have hq₁ : q₁ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  have hq₂ : q₂ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
  have h3inv : (algebraMap ℚ cuspLocalRing (1 / 3)) * (3 : cuspLocalRing) = 1 := by
    rw [← map_ofNat (algebraMap ℚ cuspLocalRing) 3, ← map_mul]; norm_num
  have hdet : Matrix.det (Matrix.of fun i j : Fin 2 ↦ pderiv (σ j) (f i).1) =
      3 * X 2 * (2 * X 1 + 1) := by
    have hσ0 : σ 0 = 0 := rfl; have hσ1 : σ 1 = 1 := rfl
    have hf0 : (f 0).1 = 3 * X 0 * X 2 + 2 * X 1 + 1 := rfl
    have hf1 : (f 1).1 = X 1 ^ 2 + X 1 + 1 := rfl
    have hpd2 (k : Fin 3) : pderiv k (2 : MvPolynomial (Fin 3) cuspLocalRing) = 0 := by
      rw [← map_ofNat C 2, pderiv_C]
    have hpd3 (k : Fin 3) : pderiv k (3 : MvPolynomial (Fin 3) cuspLocalRing) = 0 := by
      rw [← map_ofNat C 3, pderiv_C]
    have h00 : pderiv (σ 0) (f 0).1 = 3 * X 2 := by
      rw [hσ0, hf0, map_add, map_add, pderiv_mul, pderiv_mul, hpd3, zero_mul, zero_add,
        pderiv_X, pderiv_X, pderiv_mul, hpd2, zero_mul, zero_add, pderiv_X, pderiv_one]
      simp
    have h01 : pderiv (σ 1) (f 0).1 = 2 := by
      rw [hσ1, hf0, map_add, map_add, pderiv_mul, pderiv_mul, hpd3, zero_mul, zero_add,
        pderiv_X, pderiv_X, pderiv_mul, hpd2, zero_mul, zero_add, pderiv_X, pderiv_one]
      simp
    have h10 : pderiv (σ 0) (f 1).1 = 0 := by
      rw [hσ0, hf1, map_add, map_add, pderiv_pow, pderiv_X, pderiv_one]
      simp
    have h11 : pderiv (σ 1) (f 1).1 = 2 * X 1 + 1 := by
      rw [hσ1, hf1, map_add, map_add, pderiv_pow, pderiv_X, pderiv_one]
      simp
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, h00, h01, h10, h11]; ring
  have hu : IsUnit (Ideal.Quotient.mk ex14DIdeal
      (Matrix.det (Matrix.of fun i j : Fin 2 ↦ pderiv (σ j) (f i).1) * 1)) := by
    rw [mul_one, hdet]
    refine IsUnit.of_mul_eq_one
        (Ideal.Quotient.mk ex14DIdeal (X 0 * C (algebraMap ℚ cuspLocalRing (1 / 3)))) ?_
    rw [← map_mul]
    set a₁ : ex14D := Ideal.Quotient.mk ex14DIdeal (X 0)
    set a₃ : ex14D := Ideal.Quotient.mk ex14DIdeal (X 1)
    set a : ex14D := Ideal.Quotient.mk ex14DIdeal (X 2)
    set c13 : ex14D := Ideal.Quotient.mk ex14DIdeal (C (algebraMap ℚ cuspLocalRing (1 / 3)))
    have hc13 : c13 * 3 = 1 := by
      change algebraMap cuspLocalRing ex14D (algebraMap ℚ cuspLocalRing (1 / 3)) * 3 = 1
      rw [← map_ofNat (algebraMap cuspLocalRing ex14D) 3, ← map_mul, h3inv, map_one]
    have hr₁ : 3 * a₁ * a + 2 * a₃ + 1 = 0 := by
      change (Ideal.Quotient.mk ex14DIdeal (3 * X 0 * X 2 + 2 * X 1 + 1) : ex14D) = 0 at hq₁
      simp only [map_add, map_mul, map_ofNat, map_one] at hq₁
      exact hq₁
    have hr₂ : a₃ ^ 2 + a₃ + 1 = 0 := by
      change (Ideal.Quotient.mk ex14DIdeal (X 1 ^ 2 + X 1 + 1) : ex14D) = 0 at hq₂
      rwa [map_add, map_add, map_pow, map_one] at hq₂
    change (3 * a * (2 * a₃ + 1)) * (a₁ * c13) = 1
    linear_combination c13 * (2 * a₃ + 1) * hr₁ - 4 * c13 * hr₂ + hc13
  exact isStandardSmooth_of_single_minor f σ hN hu

/-- Standard-basis ideal equality of `ex 14` (`main.tex:433`) over `cuspLocalRing`. -/
theorem ex14_ideal_eq_local :
    Ideal.span ({2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) cuspLocalRing)) = ex14DIdeal := by
  let φ : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) cuspLocalRing :=
    MvPolynomial.map (algebraMap ℚ cuspLocalRing)
  have hq : Ideal.map φ (Ideal.span ({2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1, X 1 ^ 2 + X 1 + 1} :
      Set (MvPolynomial (Fin 3) ℚ))) =
      Ideal.map φ (Ideal.span ({3 * X 0 * X 2 + 2 * X 1 + 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) ℚ))) := congrArg (Ideal.map φ) ex14_ideal_eq
  rw [Ideal.map_span, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    Set.image_insert_eq, Set.image_singleton] at hq
  simpa only [ex14DIdeal, φ, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPolynomial.map_X] using hq

/-- Complete Section 3 statement for `ex 14` (`main.tex:406-434`): `ex14C ≃ₐ[Ā] Ā ⊗[A] ex14D`,
`ex14C` is standard smooth over `Ā`, and `ex4V` modulo `x₂⁶` factors through `ex14C` and
`Ā ⊗[A] ex14D`. -/
theorem ex14_factorization :
    let I_A : Ideal cuspLocalRing := Ideal.span {cuspLocalX2 ^ 6}
    let Ā := cuspLocalRing ⧸ I_A
    let mkĀ : cuspLocalRing →+* Ā := Ideal.Quotient.mk I_A
    let Ā' := ex4TargetRing ⧸ Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 6)}
    let mkĀ' : ex4TargetRing →+* Ā' :=
      Ideal.Quotient.mk (Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 6)})
    let φĀ : Ā →+* Ā' := Ideal.Quotient.lift I_A (mkĀ'.comp (algebraMap _ _)) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkĀ' (algebraMap _ _ (cuspLocalX2 ^ 6 * r)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let _ : Algebra Ā Ā' := φĀ.toAlgebra
    let B_bar := MvPolynomial (Fin 3) Ā ⧸ ex4RelIdeal.map (MvPolynomial.map mkĀ)
    let v_bar : B_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
      (aeval fun j ↦ mkĀ' (ex4V (Ideal.Quotient.mk ex4RelIdeal (X j)))) (by
        intro p hp
        have hker : ex4RelIdeal.map (MvPolynomial.map mkĀ) ≤ RingHom.ker
            (aeval (fun j ↦ mkĀ' (ex4V (Ideal.Quotient.mk ex4RelIdeal (X j)))) :
              MvPolynomial (Fin 3) Ā →ₐ[Ā] Ā').toRingHom := by
          rw [Ideal.map_le_iff_le_comap]; intro q hq
          let mkB : MvPolynomial (Fin 3) cuspLocalRing →+* ex4B := Ideal.Quotient.mk ex4RelIdeal
          let f₁ : MvPolynomial (Fin 3) cuspLocalRing →+* Ā' :=
            (aeval (fun j ↦ mkĀ' (ex4V (mkB (X j)))) :
              MvPolynomial (Fin 3) Ā →ₐ[Ā] Ā').toRingHom.comp (MvPolynomial.map mkĀ)
          let f₂ : MvPolynomial (Fin 3) cuspLocalRing →+* Ā' :=
            mkĀ'.comp (ex4V.toRingHom.comp mkB)
          have hring : f₁ = f₂ := MvPolynomial.ringHom_ext
            (fun a ↦ by
              dsimp only [f₁, f₂]
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.map_C, aeval_C]
              change φĀ (mkĀ a) = mkĀ' (ex4V (algebraMap cuspLocalRing ex4B a))
              rw [ex4V.commutes]; rfl)
            fun j ↦ by
              dsimp only [f₁, f₂]
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.map_X, aeval_X]
          have hq0 : mkB q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
          change f₁ q = 0
          rw [hring]
          change mkĀ' (ex4V (mkB q)) = 0
          rw [hq0, map_zero, map_zero]
        exact hker hp)
    Algebra.IsStandardSmooth Ā ex14C ∧
      Nonempty (ex14C ≃ₐ[Ā] (Ā ⊗[cuspLocalRing] ex14D)) ∧
      ∃ (f : B_bar →ₐ[Ā] ex14C) (w_bar : ex14C →ₐ[Ā] Ā'), w_bar.comp f = v_bar := by
  intro I_A Ā mkĀ Ā' mkĀ' φĀ _ B_bar v_bar
  let a : ex4Field := ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2))
  have ha_rel₀ : (2 * ex4a1 * ex4a3 + ex4a1) * a = 1 := by
    dsimp only [a]; rw [ex4ParamToField_X2]; exact ex4_isUnit_deriv.mul_val_inv
  have ha_rel : 3 * ex4a1 * a + 2 * ex4a3 + 1 = 0 := by
    linear_combination 4 * ex4a1 * a * ex4a3_sq - (2 * ex4a3 + 1) * ha_rel₀
  let w₀ : MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing :=
    aeval ![algebraMap ex4Field ex4TargetRing ex4a1,
      algebraMap ex4Field ex4TargetRing ex4a3, algebraMap ex4Field ex4TargetRing a]
  have hw₀ : ex14DIdeal ≤ RingHom.ker w₀.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro q (rfl | rfl)
    · change w₀ (3 * X 0 * X 2 + 2 * X 1 + 1) = 0
      dsimp only [w₀]
      simp only [map_add, map_mul, map_one, map_ofNat, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      have h := congrArg (algebraMap ex4Field ex4TargetRing) ha_rel
      simpa [map_add, map_mul, map_one, map_ofNat] using h
    · change w₀ (X 1 ^ 2 + X 1 + 1) = 0
      dsimp only [w₀]
      simp only [map_add, map_pow, map_one, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
      simpa [map_add, map_pow, map_one] using h
  let w : ex14D →ₐ[cuspLocalRing] ex4TargetRing := Ideal.Quotient.liftₐ ex14DIdeal w₀ hw₀
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
  let x₁D : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX1
  let x₂D : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
  let y₃D : ex14D := mkD (X 0) *
    ∑ i ∈ Finset.range 9, algebraMap cuspLocalRing ex14D (algebraMap ℚ cuspLocalRing
      (1 / (Nat.factorial i : ℚ))) * x₁D ^ i
  let y' : Fin 3 → ex14D := ![mkD (X 0) * x₂D, mkD (X 0 * X 1) * x₂D, y₃D]
  have hx1_cube : cuspLocalX1 ^ 3 = cuspLocalX2 ^ 2 := by
    have hcube : (cuspX1 : cuspCoordRing) ^ 3 = cuspX2 ^ 2 := by
      rw [← sub_eq_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hx2 : cuspLocalX2 = algebraMap cuspCoordRing cuspLocalRing cuspX2 := rfl
    rw [cuspLocalX1_def, hx2, ← map_pow, ← map_pow, hcube]
  have hx1_9 : cuspLocalX1 ^ 9 = cuspLocalX2 ^ 6 := by
    rw [show (9 : ℕ) = 3 * 3 by norm_num, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul,
      hx1_cube]
  have hIy : ∀ p ∈ ex4RelIdeal, eval y' (MvPolynomial.map (algebraMap cuspLocalRing ex14D) p) ∈
      Ideal.span {algebraMap cuspLocalRing ex14D (cuspLocalX2 ^ 6)} := by
    intro p hp
    have hrel : ex4RelIdeal = Ideal.span {X 0 ^ 3 - X 1 ^ 3} := rfl
    rw [hrel, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    have ha3_D : mkD (X 1) ^ 2 + mkD (X 1) + 1 = 0 := by
      have h0 : mkD (X 1 ^ 2 + X 1 + 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
      simpa [map_add, map_pow, map_one] using h0
    have hcube0 : y' 0 ^ 3 - y' 1 ^ 3 = 0 := by
      simp only [y', Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
      linear_combination (mkD (X 0) * x₂D) ^ 3 * (1 - mkD (X 1)) * ha3_D
    simp only [map_mul, map_sub, map_pow, MvPolynomial.map_X, eval_X, hcube0, zero_mul,
      Ideal.zero_mem]
  have hwX : ∀ k : Fin 3, w (mkD (X k)) =
      ![algebraMap ex4Field ex4TargetRing ex4a1, algebraMap ex4Field ex4TargetRing ex4a3,
        algebraMap ex4Field ex4TargetRing a] k := fun k ↦ by
    change w₀ (X k) = _; simp [w₀]
  have hvw : ∀ j : Fin 3, ex4V (Ideal.Quotient.mk ex4RelIdeal (X j)) - w (y' j) ∈
      Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 6)} := by
    intro j
    have hv_mk (p : MvPolynomial (Fin 3) cuspLocalRing) :
        ex4V (Ideal.Quotient.mk ex4RelIdeal p) =
          ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
            (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2) p := rfl
    fin_cases j
    · change ex4V (Ideal.Quotient.mk ex4RelIdeal (X 0)) - w (y' 0) ∈ _
      rw [hv_mk, ex4Eval_X, Matrix.cons_val_zero]
      have hwy0 : w (y' 0) = algebraMap ex4Field ex4TargetRing ex4a1 *
          algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 := by
        change w (mkD (X 0) * x₂D) = _
        rw [map_mul, hwX 0, Matrix.cons_val_zero, w.commutes]
      rw [hwy0, sub_self]; exact Ideal.zero_mem _
    · change ex4V (Ideal.Quotient.mk ex4RelIdeal (X 1)) - w (y' 1) ∈ _
      rw [hv_mk, ex4Eval_X]
      change algebraMap ex4Field ex4TargetRing ex4a1 *
          algebraMap ex4Field ex4TargetRing ex4a3 *
          algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 - w (y' 1) ∈ _
      have hwy1 : w (y' 1) = algebraMap ex4Field ex4TargetRing (ex4a1 * ex4a3) *
          algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 := by
        change w (mkD (X 0 * X 1) * x₂D) = _
        rw [map_mul, show mkD (X 0 * X 1) = mkD (X 0) * mkD (X 1) from map_mul mkD _ _,
          map_mul, hwX 0, hwX 1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          map_mul, w.commutes]
      rw [hwy1, map_mul (algebraMap ex4Field ex4TargetRing), sub_self]; exact Ideal.zero_mem _
    · change ex4V (Ideal.Quotient.mk ex4RelIdeal (X 2)) - w (y' 2) ∈ _
      rw [hv_mk, ex4Eval_X]
      change ex4Y3Series ex4a1 ex4a2 - w (y' 2) ∈ _
      let c_fac : ℕ → ex4TargetRing := fun i ↦
        algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (1 / (Nat.factorial i : ℚ)))
      let x₁T : ex4TargetRing := algebraMap cuspLocalRing ex4TargetRing cuspLocalX1
      let x₂T : ex4TargetRing := algebraMap cuspLocalRing ex4TargetRing cuspLocalX2
      have hfac_eq (i : ℕ) :
          algebraMap cuspLocalRing ex4TargetRing (algebraMap ℚ cuspLocalRing
              (1 / (Nat.factorial i : ℚ))) =
            algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field
              (1 / (Nat.factorial i : ℚ))) := by
        have hu_fac : IsUnit ((Nat.factorial i : ℕ) : ex4TargetRing) := by
          simpa using (algebraMap ex4Field ex4TargetRing).isUnit_map
            ((algebraMap ℚ ex4Field).isUnit_map
              (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))))
        refine hu_fac.mul_left_cancel ?_
        have hnat : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (f : R →+* ex4TargetRing),
            f (algebraMap ℚ R (Nat.factorial i : ℚ)) = ((Nat.factorial i : ℕ) : ex4TargetRing) :=
          fun _ _ _ f ↦ by simp only [map_natCast]
        calc ((Nat.factorial i : ℕ) : ex4TargetRing) *
              algebraMap cuspLocalRing ex4TargetRing (algebraMap ℚ cuspLocalRing
                (1 / (Nat.factorial i : ℚ)))
            = algebraMap cuspLocalRing ex4TargetRing (algebraMap ℚ cuspLocalRing
                ((Nat.factorial i : ℚ) * (1 / (Nat.factorial i : ℚ)))) := by
                rw [← hnat cuspLocalRing (algebraMap _ _), ← map_mul, ← map_mul]
          _ = 1 := by
                rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
                  map_one, map_one]
          _ = algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field
                ((Nat.factorial i : ℚ) * (1 / (Nat.factorial i : ℚ)))) := by
                rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
                  map_one, map_one]
          _ = ((Nat.factorial i : ℕ) : ex4TargetRing) *
              algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field
                (1 / (Nat.factorial i : ℚ))) := by
                rw [map_mul, map_mul, hnat ex4Field (algebraMap _ _)]
      have hwy2 : w (y' 2) = algebraMap ex4Field ex4TargetRing ex4a1 *
          ∑ i ∈ Finset.range 9, c_fac i * x₁T ^ i := by
        change w y₃D = _
        dsimp only [y₃D]; rw [map_mul, map_sum, hwX 0, Matrix.cons_val_zero]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, w.commutes, w.commutes, hfac_eq]
      have hsplit : ∑ i ∈ Finset.range 31, c_fac i * x₁T ^ i =
          (∑ i ∈ Finset.range 9, c_fac i * x₁T ^ i) +
            ∑ i ∈ Finset.Ico 9 31, c_fac i * x₁T ^ i := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (fun i ↦ c_fac i * x₁T ^ i) (Nat.zero_le 9)
            (by omega : 9 ≤ 31)]
      have hmem_pow : ∀ {k : ℕ}, 9 ≤ k → x₁T ^ k ∈
          Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 6)} := by
        intro k hk
        rw [show k = 9 + (k - 9) by omega, pow_add, show x₁T ^ 9 =
            algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 6) by
          simp only [x₁T, ← map_pow, hx1_9]]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hdiff : ex4Y3Series ex4a1 ex4a2 - w (y' 2) =
          algebraMap ex4Field ex4TargetRing ex4a1 *
            (∑ i ∈ Finset.Ico 9 31, c_fac i * x₁T ^ i) +
          algebraMap ex4Field ex4TargetRing ex4a2 * x₂T *
            (∑ i ∈ Finset.Icc 31 50, c_fac i * x₁T ^ i) := by
        have hy3 : ex4Y3Series ex4a1 ex4a2 =
            algebraMap ex4Field ex4TargetRing ex4a1 *
                (∑ i ∈ Finset.range 31, c_fac i * x₁T ^ i) +
              algebraMap ex4Field ex4TargetRing ex4a2 * x₂T *
                (∑ i ∈ Finset.Icc 31 50, c_fac i * x₁T ^ i) := rfl
        rw [hy3, hwy2, hsplit, mul_add]; ring
      rw [hdiff]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦
        Ideal.mul_mem_left _ _ (hmem_pow (Finset.mem_Ico.mp hi).1)))
        (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦
          Ideal.mul_mem_left _ _ (hmem_pow (by have := (Finset.mem_Icc.mp hi).1; omega))))
  have hfac := sec3InducedBarFactorization (cuspLocalX2 ^ 6) ex4RelIdeal ex14DIdeal
    ex14D_isStandardSmooth ex4V w y' hIy hvw
  exact ⟨hfac.1, hfac.2.1, hfac.2.2.2⟩

end Ex14

section Ex4'2

/-- Defining ideal `(a₃² + a₃ + 1, a₁²a - a₃)` of `ex4'2D` (`main.tex:463`). -/
@[expose] noncomputable def ex4'2DIdeal : Ideal (MvPolynomial (Fin 3) cuspLocalRing) :=
  Ideal.span {X 1 ^ 2 + X 1 + 1, X 0 ^ 2 * X 2 - X 1}

/-- Smooth model `D_{4'} = A[a₁, a₃, a] / (a₃² + a₃ + 1, a₁²a - a₃)` (`main.tex:463`). -/
@[expose] noncomputable def ex4'2D : Type :=
  MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4'2DIdeal

/-- Commutative ring structure on `ex4'2D`. -/
noncomputable instance instCommRingEx4'2D : CommRing ex4'2D :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4'2DIdeal))

/-- `cuspLocalRing`-algebra structure on `ex4'2D`. -/
noncomputable instance instAlgebraCuspLocalEx4'2D : Algebra cuspLocalRing ex4'2D :=
  inferInstanceAs (Algebra cuspLocalRing (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4'2DIdeal))

/-- Quotient algebra `C_{4'} = Ā[a₁, a₃, a] / (a₃² + a₃ + 1, a₁²a - a₃)` (`main.tex:463`). -/
@[expose] noncomputable def ex4'2C : Type :=
  MvPolynomial (Fin 3) (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 12}) ⧸
    ex4'2DIdeal.map (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {cuspLocalX2 ^ 12})))

/-- Commutative ring structure on `ex4'2C`. -/
noncomputable instance instCommRingEx4'2C : CommRing ex4'2C :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3)
      (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 12}) ⧸
    ex4'2DIdeal.map (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {cuspLocalX2 ^ 12})))))

/-- `Ā_{4'}`-algebra structure on `ex4'2C`. -/
noncomputable instance instAlgebraBarEx4'2C :
    Algebra (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 12}) ex4'2C :=
  inferInstanceAs (Algebra (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 12})
    (MvPolynomial (Fin 3) (cuspLocalRing ⧸ Ideal.span {cuspLocalX2 ^ 12}) ⧸
      ex4'2DIdeal.map (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {cuspLocalX2 ^ 12})))))

/-- `ex4'2D` is standard smooth over `cuspLocalRing` (`main.tex:463`). -/
theorem ex4'2D_isStandardSmooth : Algebra.IsStandardSmooth cuspLocalRing ex4'2D := by
  let f : Fin 2 → ex4'2DIdeal :=
    ![⟨X 1 ^ 2 + X 1 + 1, Ideal.subset_span (Or.inl rfl)⟩,
      ⟨X 0 ^ 2 * X 2 - X 1, Ideal.subset_span (Or.inr rfl)⟩]
  let σ : Fin 2 ↪ Fin 3 := ⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hN : (1 : MvPolynomial (Fin 3) cuspLocalRing) ∈
      (Ideal.span (Set.range fun i ↦ (f i).1)).colon ex4'2DIdeal := by
    have hsp : Ideal.span (Set.range fun i ↦ (f i).1) = ex4'2DIdeal := le_antisymm
      (Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ (f i).2)
      (Ideal.span_le.mpr <| Set.insert_subset_iff.mpr
        ⟨Ideal.subset_span ⟨0, rfl⟩, Set.singleton_subset_iff.mpr <| Ideal.subset_span ⟨1, rfl⟩⟩)
    rw [Submodule.mem_colon, hsp]; intro p hp; simpa using hp
  have h6inv : (algebraMap ℚ cuspLocalRing (-1 / 6)) * (6 : cuspLocalRing) = -1 := by
    rw [← map_ofNat (algebraMap ℚ cuspLocalRing) 6, ← map_mul]; norm_num
  have hdet : Matrix.det (Matrix.of fun i j : Fin 2 ↦ pderiv (σ j) (f i).1) =
      2 * X 0 * X 2 * (2 * X 1 + 1) := by
    have hσ0 : σ 0 = 1 := rfl; have hσ1 : σ 1 = 0 := rfl
    have hf0 : (f 0).1 = X 1 ^ 2 + X 1 + 1 := rfl
    have hf1 : (f 1).1 = X 0 ^ 2 * X 2 - X 1 := rfl
    have h00 : pderiv (σ 0) (f 0).1 = 2 * X 1 + 1 := by
      rw [hσ0, hf0, map_add, map_add, pderiv_pow, pderiv_X, pderiv_one]
      simp
    have h01 : pderiv (σ 1) (f 0).1 = 0 := by
      rw [hσ1, hf0, map_add, map_add, pderiv_pow, pderiv_X, pderiv_one]
      simp
    have h10 : pderiv (σ 0) (f 1).1 = -1 := by
      rw [hσ0, hf1, map_sub, pderiv_mul, pderiv_pow, pderiv_X, pderiv_X, pderiv_X]
      simp
    have h11 : pderiv (σ 1) (f 1).1 = 2 * X 0 * X 2 := by
      rw [hσ1, hf1, map_sub, pderiv_mul, pderiv_pow, pderiv_X, pderiv_X, pderiv_X]
      simp
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, h00, h01, h10, h11]; ring
  have hu : IsUnit (Ideal.Quotient.mk ex4'2DIdeal
      (Matrix.det (Matrix.of fun i j : Fin 2 ↦ pderiv (σ j) (f i).1) * 1)) := by
    rw [mul_one, hdet]
    refine IsUnit.of_mul_eq_one
        (Ideal.Quotient.mk ex4'2DIdeal (X 0 * X 1 ^ 2 * (2 * X 1 + 1) *
          C (algebraMap ℚ cuspLocalRing (-1 / 6)))) ?_
    rw [← map_mul]
    set a₁ : ex4'2D := Ideal.Quotient.mk ex4'2DIdeal (X 0)
    set a₃ : ex4'2D := Ideal.Quotient.mk ex4'2DIdeal (X 1)
    set a : ex4'2D := Ideal.Quotient.mk ex4'2DIdeal (X 2)
    set c16 : ex4'2D := Ideal.Quotient.mk ex4'2DIdeal (C (algebraMap ℚ cuspLocalRing (-1 / 6)))
    have hc16 : c16 * 6 = -1 := by
      change algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing (-1 / 6)) * 6 = -1
      rw [← map_ofNat (algebraMap cuspLocalRing ex4'2D) 6, ← map_mul, h6inv, map_neg, map_one]
    have hr₁ : a₃ ^ 2 + a₃ + 1 = 0 := by
      have h0 : (Ideal.Quotient.mk ex4'2DIdeal (X 1 ^ 2 + X 1 + 1) : ex4'2D) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
      rwa [map_add, map_add, map_pow, map_one] at h0
    have hr₂ : a₁ ^ 2 * a - a₃ = 0 := by
      have h0 : (Ideal.Quotient.mk ex4'2DIdeal (X 0 ^ 2 * X 2 - X 1) : ex4'2D) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
      rwa [map_sub, map_mul, map_pow] at h0
    change (2 * a₁ * a * (2 * a₃ + 1)) * (a₁ * a₃ ^ 2 * (2 * a₃ + 1) * c16) = 1
    linear_combination 2 * a₃ ^ 2 * (2 * a₃ + 1) ^ 2 * c16 * hr₂ +
      2 * (4 * a₃ ^ 3 - 3 * (a₃ - 1)) * c16 * hr₁ - hc16
  exact isStandardSmooth_of_single_minor f σ hN hu

/-- Standard-basis ideal equality of `ex 4'.2` (`main.tex:463`) over `cuspLocalRing`. -/
theorem ex4'2_ideal_eq_local :
    Ideal.span ({X 0 ^ 2 * X 1 ^ 2 * X 2 - 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) cuspLocalRing)) = ex4'2DIdeal := by
  let φ : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) cuspLocalRing :=
    MvPolynomial.map (algebraMap ℚ cuspLocalRing)
  have hq : Ideal.map φ (Ideal.span ({X 0 ^ 2 * X 1 ^ 2 * X 2 - 1, X 1 ^ 2 + X 1 + 1} :
      Set (MvPolynomial (Fin 3) ℚ))) =
      Ideal.map φ (Ideal.span ({X 0 ^ 2 * X 2 - X 1, X 1 ^ 2 + X 1 + 1} :
        Set (MvPolynomial (Fin 3) ℚ))) := congrArg (Ideal.map φ) ex4'2_ideal_eq
  rw [Ideal.map_span, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    Set.image_insert_eq, Set.image_singleton] at hq
  simp only [φ, map_sub, map_add, map_mul, map_pow, map_one, MvPolynomial.map_X] at hq
  rwa [Set.pair_comm (X 0 ^ 2 * X 2 - X 1)] at hq

/-- Complete Section 3 statement for `ex 4'.2` (`main.tex:436-464`): `ex4'2C ≃ₐ[Ā] Ā ⊗[A] ex4'2D`,
`ex4'2C` is standard smooth over `Ā`, and `ex4V` modulo `x₂¹²` factors through `ex4'2C`. -/
theorem ex4'2_factorization :
    let I_A : Ideal cuspLocalRing := Ideal.span {cuspLocalX2 ^ 12}
    let Ā := cuspLocalRing ⧸ I_A
    let mkĀ : cuspLocalRing →+* Ā := Ideal.Quotient.mk I_A
    let Ā' := ex4TargetRing ⧸ Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 12)}
    let mkĀ' : ex4TargetRing →+* Ā' :=
      Ideal.Quotient.mk (Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 12)})
    let φĀ : Ā →+* Ā' := Ideal.Quotient.lift I_A (mkĀ'.comp (algebraMap _ _)) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkĀ' (algebraMap _ _ (cuspLocalX2 ^ 12 * r)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    let _ : Algebra Ā Ā' := φĀ.toAlgebra
    let B_bar := MvPolynomial (Fin 3) Ā ⧸ ex4RelIdeal.map (MvPolynomial.map mkĀ)
    let v_bar : B_bar →ₐ[Ā] Ā' := Ideal.Quotient.liftₐ _
      (aeval fun j ↦ mkĀ' (ex4V (Ideal.Quotient.mk ex4RelIdeal (X j)))) (by
        intro p hp
        have hker : ex4RelIdeal.map (MvPolynomial.map mkĀ) ≤ RingHom.ker
            (aeval (fun j ↦ mkĀ' (ex4V (Ideal.Quotient.mk ex4RelIdeal (X j)))) :
              MvPolynomial (Fin 3) Ā →ₐ[Ā] Ā').toRingHom := by
          rw [Ideal.map_le_iff_le_comap]; intro q hq
          let mkB : MvPolynomial (Fin 3) cuspLocalRing →+* ex4B := Ideal.Quotient.mk ex4RelIdeal
          let f₁ : MvPolynomial (Fin 3) cuspLocalRing →+* Ā' :=
            (aeval (fun j ↦ mkĀ' (ex4V (mkB (X j)))) :
              MvPolynomial (Fin 3) Ā →ₐ[Ā] Ā').toRingHom.comp (MvPolynomial.map mkĀ)
          let f₂ : MvPolynomial (Fin 3) cuspLocalRing →+* Ā' :=
            mkĀ'.comp (ex4V.toRingHom.comp mkB)
          have hring : f₁ = f₂ := MvPolynomial.ringHom_ext
            (fun a ↦ by
              dsimp only [f₁, f₂]
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.map_C, aeval_C]
              change φĀ (mkĀ a) = mkĀ' (ex4V (algebraMap cuspLocalRing ex4B a))
              rw [ex4V.commutes]; rfl)
            fun j ↦ by
              dsimp only [f₁, f₂]
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.map_X, aeval_X]
          have hq0 : mkB q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
          change f₁ q = 0
          rw [hring]
          change mkĀ' (ex4V (mkB q)) = 0
          rw [hq0, map_zero, map_zero]
        exact hker hp)
    Algebra.IsStandardSmooth Ā ex4'2C ∧
      Nonempty (ex4'2C ≃ₐ[Ā] (Ā ⊗[cuspLocalRing] ex4'2D)) ∧
      ∃ (f : B_bar →ₐ[Ā] ex4'2C) (w_bar : ex4'2C →ₐ[Ā] Ā'), w_bar.comp f = v_bar := by
  intro I_A Ā mkĀ Ā' mkĀ' φĀ _ B_bar v_bar
  have ha1_ne : ex4a1 ≠ 0 := by simpa using ex4_a1_a2_algIndep.ne_zero 0
  let a : ex4Field := ex4a3 / ex4a1 ^ 2
  have ha_rel : ex4a1 ^ 2 * a - ex4a3 = 0 := by
    dsimp only [a]; field_simp [ha1_ne]; ring
  let w₀ : MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing :=
    aeval ![algebraMap ex4Field ex4TargetRing ex4a1,
      algebraMap ex4Field ex4TargetRing ex4a3, algebraMap ex4Field ex4TargetRing a]
  have hw₀ : ex4'2DIdeal ≤ RingHom.ker w₀.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro q (rfl | rfl)
    · change w₀ (X 1 ^ 2 + X 1 + 1) = 0
      dsimp only [w₀]
      simp only [map_add, map_pow, map_one, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
      simpa [map_add, map_pow, map_one] using h
    · change w₀ (X 0 ^ 2 * X 2 - X 1) = 0
      dsimp only [w₀]
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      have h := congrArg (algebraMap ex4Field ex4TargetRing) ha_rel
      simpa [map_sub, map_mul, map_pow] using h
  let w : ex4'2D →ₐ[cuspLocalRing] ex4TargetRing := Ideal.Quotient.liftₐ ex4'2DIdeal w₀ hw₀
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex4'2D := Ideal.Quotient.mk ex4'2DIdeal
  let x₁D : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX1
  let x₂D : ex4'2D := algebraMap cuspLocalRing ex4'2D cuspLocalX2
  let y₃D : ex4'2D := mkD (X 0) *
    ∑ i ∈ Finset.range 18, algebraMap cuspLocalRing ex4'2D (algebraMap ℚ cuspLocalRing
      (1 / (Nat.factorial i : ℚ))) * x₁D ^ i
  let y' : Fin 3 → ex4'2D := ![mkD (X 0) * x₂D, mkD (X 0 * X 1) * x₂D, y₃D]
  have hx1_cube : cuspLocalX1 ^ 3 = cuspLocalX2 ^ 2 := by
    have hcube : (cuspX1 : cuspCoordRing) ^ 3 = cuspX2 ^ 2 := by
      rw [← sub_eq_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hx2 : cuspLocalX2 = algebraMap cuspCoordRing cuspLocalRing cuspX2 := rfl
    rw [cuspLocalX1_def, hx2, ← map_pow, ← map_pow, hcube]
  have hx1_18 : cuspLocalX1 ^ 18 = cuspLocalX2 ^ 12 := by
    rw [show (18 : ℕ) = 3 * 6 by norm_num, show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, pow_mul,
      hx1_cube]
  have hIy : ∀ p ∈ ex4RelIdeal, eval y' (MvPolynomial.map (algebraMap cuspLocalRing ex4'2D) p) ∈
      Ideal.span {algebraMap cuspLocalRing ex4'2D (cuspLocalX2 ^ 12)} := by
    intro p hp
    have hrel : ex4RelIdeal = Ideal.span {X 0 ^ 3 - X 1 ^ 3} := rfl
    rw [hrel, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    have ha3_D : mkD (X 1) ^ 2 + mkD (X 1) + 1 = 0 := by
      have h0 : mkD (X 1 ^ 2 + X 1 + 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
      simpa [map_add, map_pow, map_one] using h0
    have hcube0 : y' 0 ^ 3 - y' 1 ^ 3 = 0 := by
      simp only [y', Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
      linear_combination (mkD (X 0) * x₂D) ^ 3 * (1 - mkD (X 1)) * ha3_D
    simp only [map_mul, map_sub, map_pow, MvPolynomial.map_X, eval_X, hcube0, zero_mul,
      Ideal.zero_mem]
  have hwX : ∀ k : Fin 3, w (mkD (X k)) =
      ![algebraMap ex4Field ex4TargetRing ex4a1, algebraMap ex4Field ex4TargetRing ex4a3,
        algebraMap ex4Field ex4TargetRing a] k := fun k ↦ by
    change w₀ (X k) = _; simp [w₀]
  have hvw : ∀ j : Fin 3, ex4V (Ideal.Quotient.mk ex4RelIdeal (X j)) - w (y' j) ∈
      Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 12)} := by
    intro j
    have hv_mk (p : MvPolynomial (Fin 3) cuspLocalRing) :
        ex4V (Ideal.Quotient.mk ex4RelIdeal p) =
          ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
            (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2) p := rfl
    fin_cases j
    · change ex4V (Ideal.Quotient.mk ex4RelIdeal (X 0)) - w (y' 0) ∈ _
      rw [hv_mk, ex4Eval_X, Matrix.cons_val_zero]
      have hwy0 : w (y' 0) = algebraMap ex4Field ex4TargetRing ex4a1 *
          algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 := by
        change w (mkD (X 0) * x₂D) = _
        rw [map_mul, hwX 0, Matrix.cons_val_zero, w.commutes]
      rw [hwy0, sub_self]; exact Ideal.zero_mem _
    · change ex4V (Ideal.Quotient.mk ex4RelIdeal (X 1)) - w (y' 1) ∈ _
      rw [hv_mk, ex4Eval_X]
      change algebraMap ex4Field ex4TargetRing ex4a1 *
          algebraMap ex4Field ex4TargetRing ex4a3 *
          algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 - w (y' 1) ∈ _
      have hwy1 : w (y' 1) = algebraMap ex4Field ex4TargetRing (ex4a1 * ex4a3) *
          algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 := by
        change w (mkD (X 0 * X 1) * x₂D) = _
        rw [map_mul, show mkD (X 0 * X 1) = mkD (X 0) * mkD (X 1) from map_mul mkD _ _,
          map_mul, hwX 0, hwX 1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          map_mul, w.commutes]
      rw [hwy1, map_mul (algebraMap ex4Field ex4TargetRing), sub_self]; exact Ideal.zero_mem _
    · change ex4V (Ideal.Quotient.mk ex4RelIdeal (X 2)) - w (y' 2) ∈ _
      rw [hv_mk, ex4Eval_X]
      change ex4Y3Series ex4a1 ex4a2 - w (y' 2) ∈ _
      let c_fac : ℕ → ex4TargetRing := fun i ↦
        algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (1 / (Nat.factorial i : ℚ)))
      let x₁T : ex4TargetRing := algebraMap cuspLocalRing ex4TargetRing cuspLocalX1
      let x₂T : ex4TargetRing := algebraMap cuspLocalRing ex4TargetRing cuspLocalX2
      have hfac_eq (i : ℕ) :
          algebraMap cuspLocalRing ex4TargetRing (algebraMap ℚ cuspLocalRing
              (1 / (Nat.factorial i : ℚ))) =
            algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field
              (1 / (Nat.factorial i : ℚ))) := by
        have hu_fac : IsUnit ((Nat.factorial i : ℕ) : ex4TargetRing) := by
          simpa using (algebraMap ex4Field ex4TargetRing).isUnit_map
            ((algebraMap ℚ ex4Field).isUnit_map
              (Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))))
        refine hu_fac.mul_left_cancel ?_
        have hnat : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (f : R →+* ex4TargetRing),
            f (algebraMap ℚ R (Nat.factorial i : ℚ)) = ((Nat.factorial i : ℕ) : ex4TargetRing) :=
          fun _ _ _ f ↦ by simp only [map_natCast]
        calc ((Nat.factorial i : ℕ) : ex4TargetRing) *
              algebraMap cuspLocalRing ex4TargetRing (algebraMap ℚ cuspLocalRing
                (1 / (Nat.factorial i : ℚ)))
            = algebraMap cuspLocalRing ex4TargetRing (algebraMap ℚ cuspLocalRing
                ((Nat.factorial i : ℚ) * (1 / (Nat.factorial i : ℚ)))) := by
                rw [← hnat cuspLocalRing (algebraMap _ _), ← map_mul, ← map_mul]
          _ = 1 := by
                rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
                  map_one, map_one]
          _ = algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field
                ((Nat.factorial i : ℚ) * (1 / (Nat.factorial i : ℚ)))) := by
                rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
                  map_one, map_one]
          _ = ((Nat.factorial i : ℕ) : ex4TargetRing) *
              algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field
                (1 / (Nat.factorial i : ℚ))) := by
                rw [map_mul, map_mul, hnat ex4Field (algebraMap _ _)]
      have hwy2 : w (y' 2) = algebraMap ex4Field ex4TargetRing ex4a1 *
          ∑ i ∈ Finset.range 18, c_fac i * x₁T ^ i := by
        change w y₃D = _
        dsimp only [y₃D]; rw [map_mul, map_sum, hwX 0, Matrix.cons_val_zero]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, w.commutes, w.commutes, hfac_eq]
      have hsplit : ∑ i ∈ Finset.range 31, c_fac i * x₁T ^ i =
          (∑ i ∈ Finset.range 18, c_fac i * x₁T ^ i) +
            ∑ i ∈ Finset.Ico 18 31, c_fac i * x₁T ^ i := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (fun i ↦ c_fac i * x₁T ^ i) (Nat.zero_le 18)
            (by omega : 18 ≤ 31)]
      have hmem_pow : ∀ {k : ℕ}, 18 ≤ k → x₁T ^ k ∈
          Ideal.span {algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 12)} := by
        intro k hk
        rw [show k = 18 + (k - 18) by omega, pow_add, show x₁T ^ 18 =
            algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ 12) by
          simp only [x₁T, ← map_pow, hx1_18]]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hdiff : ex4Y3Series ex4a1 ex4a2 - w (y' 2) =
          algebraMap ex4Field ex4TargetRing ex4a1 *
            (∑ i ∈ Finset.Ico 18 31, c_fac i * x₁T ^ i) +
          algebraMap ex4Field ex4TargetRing ex4a2 * x₂T *
            (∑ i ∈ Finset.Icc 31 50, c_fac i * x₁T ^ i) := by
        have hy3 : ex4Y3Series ex4a1 ex4a2 =
            algebraMap ex4Field ex4TargetRing ex4a1 *
                (∑ i ∈ Finset.range 31, c_fac i * x₁T ^ i) +
              algebraMap ex4Field ex4TargetRing ex4a2 * x₂T *
                (∑ i ∈ Finset.Icc 31 50, c_fac i * x₁T ^ i) := rfl
        rw [hy3, hwy2, hsplit, mul_add]; ring
      rw [hdiff]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦
        Ideal.mul_mem_left _ _ (hmem_pow (Finset.mem_Ico.mp hi).1)))
        (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i hi ↦
          Ideal.mul_mem_left _ _ (hmem_pow (by have := (Finset.mem_Icc.mp hi).1; omega))))
  have hfac := sec3InducedBarFactorization (cuspLocalX2 ^ 12) ex4RelIdeal ex4'2DIdeal
    ex4'2D_isStandardSmooth ex4V w y' hIy hvw
  exact ⟨hfac.1, hfac.2.1, hfac.2.2.2⟩

end Ex4'2

end Papers.arxiv_1508_05511
