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
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Papers.arxiv_1508_05511.Computations
public import Papers.arxiv_1508_05511.Defs

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FinCases

/-!
# Injectivity, Minor Non-Membership & `B₁` Extension for `ex 10` (`arXiv:1508.05511` `v1`)

Formalizes the algebraic assertions of Example 11 (`main.tex:365-370`):

* `ex10B`, `ex10Stage2EquivB`: equivalence between the iterated quadratic quotient
  `ex10Stage2Ring = A[Y₁, Y₂, Y₃]/(f₁)[Y₄]/(f₂)` and `A[Y₁..Y₄]/(f₁, f₂)`.
* `ex10_minor_notMem_ideal`: proves `4 Y₃ Y₄ ∉ (f₁, f₂)` in `A[Y₁..Y₄]` (`main.tex:369`).
* `ex10V`, `ex10BV`, `ex10V_injective`, `ex10BV_injective`: constructs `v : B →ₐ[A] A'` and
  proves it is injective when `A'` is a domain and `θ₃, θ₄` are algebraically independent over `A`
  (`main.tex:368`).
* `ex10B₁`, `ex10BToB₁`, `ex10V₁`, `ex10V₁_comp_ex10BToB₁`, `ex10B₁_P_mem_elkikIdeal`: constructs
  `B₁ = B[Y₅]/(-x₂² + 4Y₃Y₄Y₅)`, extends `v` to `v₁` sending `Y₅ ↦ (4θ₃θ₄)⁻¹`, and verifies
  `P = (4Y₃Y₄)² Y₅² ∈ H_{B₁/A}` with `x₂⁴ = v₁(P) ∈ A` (`main.tex:369`).

## Formalization notes

* `main.tex:369` (Example 11): prints `v(M) = x₂² y₅`, where `y₅ = 1/(4 θ₃ θ₄)`,
  whereas `v(M) = 4 θ₃ θ₄ x₂²` and `v₁(-x₂² + M Y₅) = 0` satisfy `x₂² = v(M) y₅` with
  `y₅ = (4 θ₃ θ₄)⁻¹` (`ex10V₁_Y5`). Whenever `((4 θ₃ θ₄)² - 1) x₂² ≠ 0`, one has `v(M) ≠ x₂² y₅`
  (`ex10_printed_vM_ne_x2sq_y5`).
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Ex10AlgebrasAndB

/-- `ex10LocalRing`-algebra structure on `ex10Stage1Ring`. -/
noncomputable instance instAlgebraEx10LocalStage1 : Algebra ex10LocalRing ex10Stage1Ring :=
  ((Ideal.Quotient.mk ex10Stage1Ideal).comp (Polynomial.C.comp C)).toAlgebra

/-- `ex10Stage1Ring`-algebra structure on `ex10Stage2Ring`. -/
noncomputable instance instAlgebraEx10Stage1Stage2 : Algebra ex10Stage1Ring ex10Stage2Ring :=
  ((Ideal.Quotient.mk ex10Stage2Ideal).comp Polynomial.C).toAlgebra

/-- `ex10LocalRing`-algebra structure on `ex10Stage2Ring`. -/
noncomputable instance instAlgebraEx10LocalStage2 : Algebra ex10LocalRing ex10Stage2Ring :=
  ((Ideal.Quotient.mk ex10Stage2Ideal).comp
    (Polynomial.C.comp (algebraMap ex10LocalRing ex10Stage1Ring))).toAlgebra

/-- Scalar tower `ex10LocalRing → ex10Stage1Ring → ex10Stage2Ring`. -/
instance instIsScalarTowerEx10LocalStage1Stage2 :
    IsScalarTower ex10LocalRing ex10Stage1Ring ex10Stage2Ring :=
  IsScalarTower.of_algebraMap_eq' rfl

private noncomputable def ex10Stage1Mk :
    Polynomial (MvPolynomial (Fin 2) ex10LocalRing) →+* ex10Stage1Ring where
  toFun := Ideal.Quotient.mk ex10Stage1Ideal
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

private noncomputable def ex10Stage2Mk : Polynomial ex10Stage1Ring →+* ex10Stage2Ring where
  toFun := Ideal.Quotient.mk ex10Stage2Ideal
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

private lemma ex10Stage1_algebraMap (a : ex10LocalRing) :
    algebraMap ex10LocalRing ex10Stage1Ring a = ex10Stage1Mk (Polynomial.C (C a)) := rfl

private lemma ex10Stage2_algebraMap (a : ex10LocalRing) :
    algebraMap ex10LocalRing ex10Stage2Ring a =
      ex10Stage2Mk (Polynomial.C (algebraMap ex10LocalRing ex10Stage1Ring a)) := rfl

private lemma ex10Stage1_ringHom_ext {S : Type*} [CommRing S] {f g : ex10Stage1Ring →+* S}
    (h : f.comp ex10Stage1Mk = g.comp ex10Stage1Mk) : f = g :=
  Ideal.Quotient.ringHom_ext (I := ex10Stage1Ideal) h

private lemma ex10Stage2_ringHom_ext {S : Type*} [CommRing S] {f g : ex10Stage2Ring →+* S}
    (h : f.comp ex10Stage2Mk = g.comp ex10Stage2Mk) : f = g :=
  Ideal.Quotient.ringHom_ext (I := ex10Stage2Ideal) h

/-- Defining ideal `(Y₃² - x₂² Y₁ Y₂, Y₄² - x₂ Y₂ Y₃)` of `B` in `A[Y₁..Y₄]`
(`main.tex:365-366`). -/
@[expose] noncomputable def ex10RelIdealB : Ideal (MvPolynomial (Fin 4) ex10LocalRing) :=
  Ideal.span {X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1, X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2}

/-- Algebra `B = A[Y₁, Y₂, Y₃, Y₄] / (f₁, f₂)` of `ex 10` (`main.tex:365`). -/
@[expose] noncomputable def ex10B : Type :=
  MvPolynomial (Fin 4) ex10LocalRing ⧸ ex10RelIdealB

/-- Commutative ring structure on `ex10B`. -/
noncomputable instance instCommRingEx10B : CommRing ex10B :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 4) ex10LocalRing ⧸ ex10RelIdealB))

/-- `ex10LocalRing`-algebra structure on `ex10B`. -/
noncomputable instance instAlgebraEx10LocalEx10B : Algebra ex10LocalRing ex10B :=
  inferInstanceAs (Algebra ex10LocalRing (MvPolynomial (Fin 4) ex10LocalRing ⧸ ex10RelIdealB))

private noncomputable def ex10BMk : MvPolynomial (Fin 4) ex10LocalRing →ₐ[ex10LocalRing] ex10B :=
  Ideal.Quotient.mkₐ ex10LocalRing ex10RelIdealB

private lemma ex10B_ringHom_ext {S : Type*} [CommRing S] {f g : ex10B →+* S}
    (h : f.comp ex10BMk.toRingHom = g.comp ex10BMk.toRingHom) : f = g :=
  Ideal.Quotient.ringHom_ext (I := ex10RelIdealB) h

/-- Characteristic zero instance on `ex10LocalRing`. -/
instance instCharZeroEx10LocalRing : CharZero ex10LocalRing :=
  (RingHom.charZero_iff (algebraMap ℚ ex10LocalRing).injective).mp inferInstance

/-- Minor non-membership (`main.tex:369`): `4 Y₃ Y₄ ∉ (f₁, f₂)` in `ex10LocalRing[Y₁..Y₄]`. -/
theorem ex10_minor_notMem_ideal :
    (4 * X 2 * X 3 : MvPolynomial (Fin 4) ex10LocalRing) ∉ ex10RelIdealB := by
  intro hmem
  let ev : MvPolynomial (Fin 4) ex10LocalRing →ₐ[ex10LocalRing] ex10LocalRing :=
    aeval ![1, 1, ex10LocalX2, ex10LocalX2]
  have hker : ex10RelIdealB ≤ RingHom.ker ev.toRingHom := by
    rw [ex10RelIdealB, Ideal.span_le]
    rintro p (rfl | rfl)
    · change ev _ = 0; simp [ev]
    · change ev _ = 0; simp [ev]; ring
  have h0 : ev (4 * X 2 * X 3) = 0 := hker hmem
  have hval : 4 * ex10LocalX2 ^ 2 = 0 := by
    simpa [ev, map_mul, map_ofNat, aeval_X] using h0
  have h4 : (4 : ex10LocalRing) ≠ 0 := by norm_num
  exact ex10LocalX2_ne_zero (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hval).resolve_left h4))

private noncomputable def ex10Poly1ToB :
    MvPolynomial (Fin 2) ex10LocalRing →ₐ[ex10LocalRing] ex10B :=
  aeval ![ex10BMk (X 0), ex10BMk (X 1)]

private noncomputable def ex10Stage1PolyToB :
    Polynomial (MvPolynomial (Fin 2) ex10LocalRing) →+* ex10B :=
  Polynomial.eval₂RingHom ex10Poly1ToB.toRingHom (ex10BMk (X 2))

private lemma ex10Stage1PolyToB_ker :
    ex10Stage1Ideal ≤ RingHom.ker ex10Stage1PolyToB := by
  have hs1 : ex10Stage1Ideal = Ideal.span (Singleton.singleton (Polynomial.X ^ 2 -
      Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) :
        Set (Polynomial (MvPolynomial (Fin 2) ex10LocalRing))) := rfl
  rw [hs1, Ideal.span_le, Set.singleton_subset_iff]
  change ex10Stage1PolyToB (Polynomial.X ^ 2 -
    Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) = 0
  have h1 : ex10Stage1PolyToB (Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) =
      ex10BMk (C (ex10LocalX2 ^ 2) * X 0 * X 1) := by
    dsimp only [ex10Stage1PolyToB]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change ex10Poly1ToB (C (ex10LocalX2 ^ 2) * X 0 * X 1) = _
    rw [map_mul, map_mul, ex10Poly1ToB, aeval_C, aeval_X, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← ex10BMk.commutes, ← map_mul]
    dsimp; rw [← map_mul]
  rw [map_sub, map_pow]
  change ex10Stage1PolyToB Polynomial.X ^ 2 -
    ex10Stage1PolyToB (Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) = 0
  have hx : ex10Stage1PolyToB Polynomial.X = ex10BMk (X 2) := by
    simp [ex10Stage1PolyToB]
  rw [hx, h1, ← map_pow, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))

private noncomputable def ex10Stage1ToB : ex10Stage1Ring →+* ex10B :=
  Ideal.Quotient.lift ex10Stage1Ideal ex10Stage1PolyToB ex10Stage1PolyToB_ker

private noncomputable def ex10Stage2PolyToB : Polynomial ex10Stage1Ring →+* ex10B :=
  Polynomial.eval₂RingHom ex10Stage1ToB (ex10BMk (X 3))

private lemma ex10Stage2PolyToB_ker :
    ex10Stage2Ideal ≤ RingHom.ker ex10Stage2PolyToB := by
  have hs2 : ex10Stage2Ideal = Ideal.span (Singleton.singleton (Polynomial.X ^ 2 -
      Polynomial.C (Ideal.Quotient.mk ex10Stage1Ideal
        (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X))) :
        Set (Polynomial ex10Stage1Ring)) := rfl
  rw [hs2, Ideal.span_le, Set.singleton_subset_iff]
  let g₂ : Polynomial ex10Stage1Ring := Polynomial.X ^ 2 -
    Polynomial.C (ex10Stage1Mk (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X))
  change ex10Stage2PolyToB g₂ = 0
  have hs1 : ex10Stage1ToB (ex10Stage1Mk (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X)) =
      ex10BMk (C ex10LocalX2 * X 1 * X 2) := by
    change ex10Stage1PolyToB (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X) = _
    rw [map_mul]
    dsimp only [ex10Stage1PolyToB]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    change ex10Poly1ToB (C ex10LocalX2 * X 1) * ex10BMk (X 2) = _
    rw [map_mul, ex10Poly1ToB, aeval_C, aeval_X, Matrix.cons_val_one, ← ex10BMk.commutes]
    dsimp; rw [← map_mul, ← map_mul]
  dsimp only [g₂]
  rw [map_sub, map_pow]
  dsimp only [ex10Stage2PolyToB]
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, hs1,
    ← map_pow, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))

private noncomputable def ex10Stage2Fwd : ex10Stage2Ring →ₐ[ex10LocalRing] ex10B :=
  { Ideal.Quotient.lift ex10Stage2Ideal ex10Stage2PolyToB ex10Stage2PolyToB_ker with
    commutes' := fun a ↦ by
      rw [ex10Stage2_algebraMap, ex10Stage1_algebraMap]
      change ex10Stage2PolyToB (Polynomial.C (ex10Stage1Mk (Polynomial.C (C a)))) = _
      have h1 : ex10Stage1ToB (ex10Stage1Mk (Polynomial.C (C a))) = ex10BMk (C a) := by
        change ex10Stage1PolyToB (Polynomial.C (C a)) = _
        simp [ex10Stage1PolyToB, ex10Poly1ToB]
      dsimp only [ex10Stage2PolyToB]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, h1, ← ex10BMk.commutes]
      rfl }

private lemma ex10Stage2Fwd_X01 (k : Fin 2) :
    ex10Stage2Fwd (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X k))))) =
      ex10BMk (X k.castSucc.castSucc) := by
  change ex10Stage2PolyToB (Polynomial.C (ex10Stage1Mk (Polynomial.C (X k)))) = _
  dsimp only [ex10Stage2PolyToB]
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  change ex10Stage1PolyToB (Polynomial.C (X k)) = _
  dsimp only [ex10Stage1PolyToB]
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  change ex10Poly1ToB (X k) = _
  fin_cases k <;> simp [ex10Poly1ToB]

private lemma ex10Stage2Fwd_X2 :
    ex10Stage2Fwd (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X))) = ex10BMk (X 2) := by
  change ex10Stage2PolyToB (Polynomial.C (ex10Stage1Mk Polynomial.X)) = _
  dsimp only [ex10Stage2PolyToB]
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  change ex10Stage1PolyToB Polynomial.X = _
  simp [ex10Stage1PolyToB]

private lemma ex10Stage2Fwd_X3 : ex10Stage2Fwd (ex10Stage2Mk Polynomial.X) = ex10BMk (X 3) := by
  change ex10Stage2PolyToB Polynomial.X = _; simp [ex10Stage2PolyToB]

private noncomputable def ex10BToStage2Poly :
    MvPolynomial (Fin 4) ex10LocalRing →ₐ[ex10LocalRing] ex10Stage2Ring :=
  aeval ![ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 0)))),
    ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 1)))),
    ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)),
    ex10Stage2Mk Polynomial.X]

private noncomputable def ex10Stage2Bwd : ex10B →ₐ[ex10LocalRing] ex10Stage2Ring :=
  Ideal.Quotient.liftₐ ex10RelIdealB ex10BToStage2Poly fun p hp ↦ by
    have hbx0 : ex10BToStage2Poly (X 0) =
        ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 0)))) := by
      simp [ex10BToStage2Poly]
    have hbx1 : ex10BToStage2Poly (X 1) =
        ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 1)))) := by
      simp [ex10BToStage2Poly]
    have hbx2 : ex10BToStage2Poly (X 2) =
        ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)) := by
      simp [ex10BToStage2Poly]
    have hbx3 : ex10BToStage2Poly (X 3) = ex10Stage2Mk Polynomial.X := by simp [ex10BToStage2Poly]
    have hkerB : ex10RelIdealB ≤ RingHom.ker ex10BToStage2Poly.toRingHom := by
      rw [ex10RelIdealB, Ideal.span_le]
      rintro q (rfl | rfl)
      · change ex10BToStage2Poly (X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1) = 0
        rw [map_sub, map_pow, map_mul, map_mul, hbx0, hbx1, hbx2]
        dsimp only [ex10BToStage2Poly]
        rw [aeval_C, ex10Stage2_algebraMap, ex10Stage1_algebraMap]
        have h0 : ex10Stage1Mk (Polynomial.X ^ 2 -
            Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hfold : ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)) ^ 2 -
            ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (C (ex10LocalX2 ^ 2))))) *
              ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 0)))) *
              ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 1)))) =
            ex10Stage2Mk (Polynomial.C (ex10Stage1Mk
              (Polynomial.X ^ 2 - Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)))) := by
          simp only [map_sub, map_pow, map_mul]
        rw [hfold, h0, map_zero, map_zero]
      · change ex10BToStage2Poly (X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2) = 0
        rw [map_sub, map_pow, map_mul, map_mul, hbx1, hbx2, hbx3]
        dsimp only [ex10BToStage2Poly]
        rw [aeval_C, ex10Stage2_algebraMap, ex10Stage1_algebraMap]
        have hfold : ex10Stage2Mk Polynomial.X ^ 2 -
            ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (C ex10LocalX2)))) *
              ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 1)))) *
              ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)) =
            ex10Stage2Mk (Polynomial.X ^ 2 -
              Polynomial.C (ex10Stage1Mk (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X))) := by
          simp only [map_sub, map_pow, map_mul, mul_assoc]
        rw [hfold]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact hkerB hp

/-- Canonical `ex10LocalRing`-algebra equivalence `ex10Stage2Ring ≃ₐ[ex10LocalRing] ex10B`
(`main.tex:367`). -/
noncomputable def ex10Stage2EquivB : ex10Stage2Ring ≃ₐ[ex10LocalRing] ex10B := by
  have hbx0 : ex10BToStage2Poly (X 0) =
      ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 0)))) := by simp [ex10BToStage2Poly]
  have hbx1 : ex10BToStage2Poly (X 1) =
      ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X 1)))) := by simp [ex10BToStage2Poly]
  have hbx2 : ex10BToStage2Poly (X 2) =
      ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)) := by simp [ex10BToStage2Poly]
  have hbx3 : ex10BToStage2Poly (X 3) = ex10Stage2Mk Polynomial.X := by simp [ex10BToStage2Poly]
  refine AlgEquiv.ofAlgHom ex10Stage2Fwd ex10Stage2Bwd ?_ ?_
  · apply AlgHom.toRingHom_injective; apply ex10B_ringHom_ext
    refine MvPolynomial.ringHom_ext (fun a ↦ (ex10Stage2Fwd.comp ex10Stage2Bwd).commutes a)
      fun k ↦ ?_
    change ex10Stage2Fwd (ex10Stage2Bwd (ex10BMk (X k))) = ex10BMk (X k)
    have hbk : ex10Stage2Bwd (ex10BMk (X k)) = ex10BToStage2Poly (X k) := rfl
    rw [hbk]
    fin_cases k <;> dsimp
    · rw [hbx0]; exact ex10Stage2Fwd_X01 0
    · rw [hbx1]; exact ex10Stage2Fwd_X01 1
    · rw [hbx2]; exact ex10Stage2Fwd_X2
    · rw [hbx3]; exact ex10Stage2Fwd_X3
  · apply AlgHom.toRingHom_injective; apply ex10Stage2_ringHom_ext
    apply Polynomial.ringHom_ext
    · intro s
      refine RingHom.congr_fun (ex10Stage1_ringHom_ext
        (f := ((ex10Stage2Bwd.comp ex10Stage2Fwd).toRingHom.comp ex10Stage2Mk).comp Polynomial.C)
        (g := ((AlgHom.id ex10LocalRing ex10Stage2Ring).toRingHom.comp
          ex10Stage2Mk).comp Polynomial.C) ?_) s
      apply Polynomial.ringHom_ext
      · intro r
        refine RingHom.congr_fun (MvPolynomial.ringHom_ext
          (f := ((((ex10Stage2Bwd.comp ex10Stage2Fwd).toRingHom.comp ex10Stage2Mk).comp
            Polynomial.C).comp ex10Stage1Mk).comp Polynomial.C)
          (g := ((((AlgHom.id ex10LocalRing ex10Stage2Ring).toRingHom.comp
            ex10Stage2Mk).comp Polynomial.C).comp ex10Stage1Mk).comp Polynomial.C)
          ?_ ?_) r
        · intro a
          change (ex10Stage2Bwd.comp ex10Stage2Fwd)
              (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (C a))))) =
            ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (C a))))
          rw [← ex10Stage1_algebraMap, ← ex10Stage2_algebraMap]
          exact (ex10Stage2Bwd.comp ex10Stage2Fwd).commutes a
        · intro k
          change ex10Stage2Bwd (ex10Stage2Fwd
            (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X k)))))) = _
          rw [ex10Stage2Fwd_X01 k]
          fin_cases k <;> [exact hbx0; exact hbx1]
      · change ex10Stage2Bwd (ex10Stage2Fwd
          (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)))) = _
        rw [ex10Stage2Fwd_X2]; exact hbx2
    · change ex10Stage2Bwd (ex10Stage2Fwd (ex10Stage2Mk Polynomial.X)) = _
      rw [ex10Stage2Fwd_X3]; exact hbx3

/-- `ex10Stage2EquivB` transfers `IsDomain` from `ex10Stage2Ring` to `ex10B`. -/
instance instIsDomainEx10B : IsDomain ex10B :=
  let _ : IsDomain ex10Stage2Ring := ex10_stage2_isDomain
  ex10Stage2EquivB.symm.injective.isDomain ex10Stage2EquivB.symm.toRingHom

end Ex10AlgebrasAndB

section Ex10MorphismAndInjectivity

/-- Stage-1 evaluation morphism `R₁ →ₐ[A] A'` of `ex 10` (`main.tex:365-368`). -/
noncomputable def ex10Stage1V {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) : ex10Stage1Ring →ₐ[ex10LocalRing] A' :=
  let x₂ : A' := algebraMap ex10LocalRing A' ex10LocalX2
  let y₁ : A' := (θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2
  let y₂ : A' := (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')
  let y₃ : A' := x₂ * θ₃
  let φ₁ : MvPolynomial (Fin 2) ex10LocalRing →+* A' := (aeval ![y₁, y₂]).toRingHom
  let φ₂ : Polynomial (MvPolynomial (Fin 2) ex10LocalRing) →+* A' :=
    Polynomial.eval₂RingHom φ₁ y₃
  have hker : ex10Stage1Ideal ≤ RingHom.ker φ₂ := by
    have hs1 : ex10Stage1Ideal = Ideal.span (Singleton.singleton (Polynomial.X ^ 2 -
        Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) :
          Set (Polynomial (MvPolynomial (Fin 2) ex10LocalRing))) := rfl
    rw [hs1, Ideal.span_le, Set.singleton_subset_iff]
    change φ₂ (Polynomial.X ^ 2 - Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)) = 0
    simp only [φ₂, φ₁, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc y₃ ^ 2 - x₂ ^ 2 * y₁ * y₂
        = x₂ ^ 2 * (θ₃ : A') ^ 2 - x₂ ^ 2 * ((θ₃ : A') ^ 2 *
            ((θ₃ : A') * (↑(θ₃⁻¹) : A')) * ((θ₄ : A') * (↑(θ₄⁻¹) : A')) ^ 2) := by
          simp only [y₁, y₂, y₃]; ring
      _ = 0 := by simp [Units.mul_inv]
  { Ideal.Quotient.lift ex10Stage1Ideal φ₂ hker with
    commutes' := fun a ↦ by
      rw [ex10Stage1_algebraMap]
      change φ₂ (Polynomial.C (C a)) = _
      simp [φ₂, φ₁] }

private lemma ex10Stage1V_mk {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) (p : Polynomial (MvPolynomial (Fin 2) ex10LocalRing)) :
    ex10Stage1V θ₃ θ₄ (ex10Stage1Mk p) =
      Polynomial.eval₂RingHom
        (aeval ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2,
          (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')]).toRingHom
        (algebraMap ex10LocalRing A' ex10LocalX2 * θ₃) p := by
  change Ideal.Quotient.lift ex10Stage1Ideal
    (Polynomial.eval₂RingHom
      (aeval ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2,
        (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')]).toRingHom
      (algebraMap ex10LocalRing A' ex10LocalX2 * θ₃)) _
    (Ideal.Quotient.mk ex10Stage1Ideal p) = _
  exact Ideal.Quotient.lift_mk _ _ _

/-- Stage-2 evaluation morphism `ex10Stage2Ring →ₐ[A] A'` of `ex 10` (`main.tex:365-368`). -/
noncomputable def ex10V {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) : ex10Stage2Ring →ₐ[ex10LocalRing] A' :=
  let x₂ : A' := algebraMap ex10LocalRing A' ex10LocalX2
  let y₄ : A' := x₂ * θ₄
  let φ₃ : Polynomial ex10Stage1Ring →+* A' :=
    Polynomial.eval₂RingHom (ex10Stage1V θ₃ θ₄).toRingHom y₄
  have hker : ex10Stage2Ideal ≤ RingHom.ker φ₃ := by
    have hs2 : ex10Stage2Ideal = Ideal.span (Singleton.singleton (Polynomial.X ^ 2 -
        Polynomial.C (Ideal.Quotient.mk ex10Stage1Ideal
          (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X))) :
          Set (Polynomial ex10Stage1Ring)) := rfl
    rw [hs2, Ideal.span_le, Set.singleton_subset_iff]
    let u₁ : ex10Stage1Ring := ex10Stage1Mk (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X)
    let g₂ : Polynomial ex10Stage1Ring := Polynomial.X ^ 2 - Polynomial.C u₁
    change φ₃ g₂ = 0
    have hv1 : ex10Stage1V θ₃ θ₄ u₁ = x₂ * ((θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')) * (x₂ * θ₃) := by
      dsimp only [u₁]; rw [ex10Stage1V_mk]; simp [x₂]
    dsimp only [g₂]
    rw [map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hv1]
    calc y₄ ^ 2 - x₂ * ((θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')) * (x₂ * θ₃)
        = x₂ ^ 2 * (θ₄ : A') ^ 2 - x₂ ^ 2 * (θ₄ : A') ^ 2 *
            ((θ₃ : A') * (↑(θ₃⁻¹) : A')) := by simp only [y₄]; ring
      _ = 0 := by simp [Units.mul_inv]
  { Ideal.Quotient.lift ex10Stage2Ideal φ₃ hker with
    commutes' := fun a ↦ by
      rw [ex10Stage2_algebraMap]
      change φ₃ (Polynomial.C (algebraMap ex10LocalRing ex10Stage1Ring a)) = _
      simp [φ₃, AlgHom.commutes] }

private lemma ex10V_mk {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) (p : Polynomial ex10Stage1Ring) :
    ex10V θ₃ θ₄ (ex10Stage2Mk p) =
      Polynomial.eval₂RingHom (ex10Stage1V θ₃ θ₄).toRingHom
        (algebraMap ex10LocalRing A' ex10LocalX2 * θ₄) p := by
  change Ideal.Quotient.lift ex10Stage2Ideal
    (Polynomial.eval₂RingHom (ex10Stage1V θ₃ θ₄).toRingHom
      (algebraMap ex10LocalRing A' ex10LocalX2 * θ₄)) _
    (Ideal.Quotient.mk ex10Stage2Ideal p) = _
  exact Ideal.Quotient.lift_mk _ _ _

/-- Evaluation morphism `ex10B →ₐ[A] A'` of `ex 10` (`main.tex:365-368`). -/
@[expose] noncomputable def ex10BV {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) : ex10B →ₐ[ex10LocalRing] A' :=
  let x₂ : A' := algebraMap ex10LocalRing A' ex10LocalX2
  let y : Fin 4 → A' :=
    ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A'), x₂ * θ₃, x₂ * θ₄]
  Ideal.Quotient.liftₐ ex10RelIdealB (aeval y) fun p hp ↦ by
    change aeval y p = 0
    have h12 := ex10_eval_and_minor (A' := A') θ₃ θ₄
    refine Submodule.span_induction (by
      rintro q (rfl | rfl)
      · exact h12.1
      · exact h12.2.1) (by simp) (fun _ _ _ _ ha hb ↦ by simp_all)
      (fun r _ _ ha ↦ by simp_all) hp

/-- Action of `ex10BV` on quotient classes in `ex10B`. -/
theorem ex10BV_mk {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A'] (θ₃ θ₄ : A'ˣ)
    (p : MvPolynomial (Fin 4) ex10LocalRing) :
    ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB p) =
      aeval ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A'),
        algebraMap ex10LocalRing A' ex10LocalX2 * θ₃,
        algebraMap ex10LocalRing A' ex10LocalX2 * θ₄] p := rfl

/-- Compatibility `ex10BV θ₃ θ₄ ∘ ex10Stage2EquivB = ex10V θ₃ θ₄`. -/
theorem ex10BV_comp_equiv {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A'] (θ₃ θ₄ : A'ˣ) :
    (ex10BV θ₃ θ₄).comp ex10Stage2EquivB.toAlgHom = ex10V θ₃ θ₄ := by
  apply AlgHom.toRingHom_injective; apply ex10Stage2_ringHom_ext
  apply Polynomial.ringHom_ext
  · intro s
    refine RingHom.congr_fun (ex10Stage1_ringHom_ext
      (f := (((ex10BV θ₃ θ₄).comp ex10Stage2EquivB.toAlgHom).toRingHom.comp
        ex10Stage2Mk).comp Polynomial.C)
      (g := ((ex10V θ₃ θ₄).toRingHom.comp ex10Stage2Mk).comp Polynomial.C) ?_) s
    apply Polynomial.ringHom_ext
    · intro r
      refine RingHom.congr_fun (MvPolynomial.ringHom_ext
        (f := (((((ex10BV θ₃ θ₄).comp ex10Stage2EquivB.toAlgHom).toRingHom.comp
          ex10Stage2Mk).comp Polynomial.C).comp ex10Stage1Mk).comp Polynomial.C)
        (g := ((((ex10V θ₃ θ₄).toRingHom.comp ex10Stage2Mk).comp
          Polynomial.C).comp ex10Stage1Mk).comp Polynomial.C) ?_ ?_) r
      · intro a
        change ((ex10BV θ₃ θ₄).comp ex10Stage2EquivB.toAlgHom)
            (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (C a))))) =
          ex10V θ₃ θ₄ (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (C a)))))
        rw [← ex10Stage1_algebraMap, ← ex10Stage2_algebraMap, AlgHom.commutes, AlgHom.commutes]
      · intro k
        have heq : ex10Stage2EquivB
            (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X k))))) =
            ex10BMk (X k.castSucc.castSucc) := ex10Stage2Fwd_X01 k
        change ex10BV θ₃ θ₄ (ex10Stage2EquivB
            (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X k)))))) =
          ex10V θ₃ θ₄ (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk (Polynomial.C (X k)))))
        rw [heq, ex10V_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ex10Stage1V_mk, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C]
        change ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (X k.castSucc.castSucc)) = _
        rw [ex10BV_mk]; fin_cases k <;> simp
    · have heq : ex10Stage2EquivB (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X))) =
          ex10BMk (X 2) := ex10Stage2Fwd_X2
      change ex10BV θ₃ θ₄ (ex10Stage2EquivB
          (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)))) =
        ex10V θ₃ θ₄ (ex10Stage2Mk (Polynomial.C (ex10Stage1Mk Polynomial.X)))
      rw [heq, ex10V_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ex10Stage1V_mk]
      change ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (X 2)) = _
      rw [ex10BV_mk]; simp
  · have heq : ex10Stage2EquivB (ex10Stage2Mk Polynomial.X) = ex10BMk (X 3) := ex10Stage2Fwd_X3
    change ex10BV θ₃ θ₄ (ex10Stage2EquivB (ex10Stage2Mk Polynomial.X)) =
      ex10V θ₃ θ₄ (ex10Stage2Mk Polynomial.X)
    rw [heq, ex10V_mk]
    change ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (X 3)) = _
    rw [ex10BV_mk]; simp

private lemma ex10_fin2_eval_inj {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) (halg : AlgebraicIndependent ex10LocalRing ![(θ₃ : A'), (θ₄ : A')]) :
    Function.Injective
      (aeval ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')] :
        MvPolynomial (Fin 2) ex10LocalRing →ₐ[ex10LocalRing] A') := by
  let v₂ : MvPolynomial (Fin 2) ex10LocalRing →ₐ[ex10LocalRing] A' :=
    aeval ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')]
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_contra hp0
  have hpne : p ≠ 0 := hp0
  let D := p.totalDegree
  let f : (Fin 2 →₀ ℕ) → Fin 2 →₀ ℕ := fun d ↦
    Finsupp.single 0 (D + 3 * d 0 - d 1) + Finsupp.single 1 (2 * D + 2 * d 1 - 2 * d 0)
  let q : MvPolynomial (Fin 2) ex10LocalRing :=
    ∑ d ∈ p.support, monomial (f d) (p.coeff d)
  have hdeg (d : Fin 2 →₀ ℕ) (hd : d ∈ p.support) : d 0 + d 1 ≤ D := by
    have h1 := Finset.le_sup (f := fun e : Fin 2 →₀ ℕ ↦ e.sum fun _ m ↦ m) hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    exact h1
  have hfinj : ∀ d₁ ∈ p.support, ∀ d₂ ∈ p.support, f d₁ = f d₂ → d₁ = d₂ := by
    intro d₁ h₁ d₂ h₂ hfeq
    have hd1 := hdeg d₁ h₁; have hd2 := hdeg d₂ h₂
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) hfeq
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) hfeq
    simp only [f, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, add_zero, zero_add] at h0 h1
    have h0' : d₁ 0 = d₂ 0 := by omega
    have h1' : d₁ 1 = d₂ 1 := by omega
    exact Finsupp.ext fun i ↦ by fin_cases i <;> [exact h0'; exact h1']
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hpne
  have hq0 : q ≠ 0 := fun hq ↦ by
    have hcq := congrArg (fun r : MvPolynomial (Fin 2) ex10LocalRing ↦ r.coeff (f d₀)) hq
    rw [coeff_sum, Finset.sum_eq_single d₀
      (fun d hd hne ↦ by
        rw [coeff_monomial, ite_eq_right (fun h ↦ absurd (hfinj d hd d₀ hd₀ h) hne)])
      (fun h ↦ absurd hd₀ h), coeff_monomial] at hcq
    simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero] at hcq
    exact Finsupp.mem_support_iff.mp hd₀ hcq
  have hterm (d : Fin 2 →₀ ℕ) (hd : d ∈ p.support) :
      (θ₃ : A') ^ (D + 3 * d 0 - d 1) * (θ₄ : A') ^ (2 * D + 2 * d 1 - 2 * d 0) =
        (θ₃ : A') ^ D * (θ₄ : A') ^ (2 * D) *
          (((θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2) ^ d 0 *
            ((θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')) ^ d 1) := by
    have hle := hdeg d hd
    have he0 : D + 3 * d 0 - d 1 = (D - d 1) + 3 * d 0 := by omega
    have he1 : 2 * D + 2 * d 1 - 2 * d 0 = (2 * D - 2 * d 0) + 2 * d 1 := by omega
    have h3 : (θ₃ : A') ^ (D - d 1) = (θ₃ : A') ^ D * (↑(θ₃⁻¹) : A') ^ d 1 := by
      calc (θ₃ : A') ^ (D - d 1)
          = (θ₃ : A') ^ (D - d 1) * ((θ₃ : A') * (↑(θ₃⁻¹) : A')) ^ d 1 := by
            simp [Units.mul_inv]
        _ = ((θ₃ : A') ^ (D - d 1) * (θ₃ : A') ^ d 1) * (↑(θ₃⁻¹) : A') ^ d 1 := by
            rw [mul_pow]; ring
        _ = (θ₃ : A') ^ D * (↑(θ₃⁻¹) : A') ^ d 1 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h4 : (θ₄ : A') ^ (2 * D - 2 * d 0) =
        (θ₄ : A') ^ (2 * D) * (↑(θ₄⁻¹) : A') ^ (2 * d 0) := by
      calc (θ₄ : A') ^ (2 * D - 2 * d 0)
          = (θ₄ : A') ^ (2 * D - 2 * d 0) * ((θ₄ : A') * (↑(θ₄⁻¹) : A')) ^ (2 * d 0) := by
            simp [Units.mul_inv]
        _ = ((θ₄ : A') ^ (2 * D - 2 * d 0) * (θ₄ : A') ^ (2 * d 0)) *
              (↑(θ₄⁻¹) : A') ^ (2 * d 0) := by
            rw [mul_pow]; ring
        _ = (θ₄ : A') ^ (2 * D) * (↑(θ₄⁻¹) : A') ^ (2 * d 0) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [he0, he1, pow_add, pow_add, h3, h4, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show 2 * d 0 = d 0 * 2 by ring, pow_mul]; ring
  have hqev : aeval ![(θ₃ : A'), (θ₄ : A')] q =
      (θ₃ : A') ^ D * (θ₄ : A') ^ (2 * D) * v₂ p := by
    rw [map_sum]
    conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [f, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hterm d hd]; ring
  have hv0 : v₂ p = 0 := hp
  rw [hv0, mul_zero] at hqev
  exact hq0 ((algebraicIndependent_iff_injective_aeval.mp halg)
    (hqev.trans (map_zero (aeval ![(θ₃ : A'), (θ₄ : A')])).symm))

/-- Injectivity of stage-1 morphism `ex10Stage1V` (`main.tex:368`). -/
theorem ex10Stage1V_injective {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) (halg : AlgebraicIndependent ex10LocalRing ![(θ₃ : A'), (θ₄ : A')]) :
    Function.Injective (ex10Stage1V θ₃ θ₄) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f₁ : Polynomial (MvPolynomial (Fin 2) ex10LocalRing) :=
    Polynomial.X ^ 2 - Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 * X 1)
  have hm : f₁.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hnd : f₁.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  let r := q %ₘ f₁
  have hqr : Ideal.Quotient.mk ex10Stage1Ideal q = Ideal.Quotient.mk ex10Stage1Ideal r := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    change q - r ∈ Ideal.span {f₁}; rw [Ideal.mem_span_singleton]
    exact ⟨q /ₘ f₁, by dsimp only [r]; nth_rw 1 [← Polynomial.modByMonic_add_div q f₁]; ring⟩
  have hrlt : r.natDegree < 2 :=
    (Polynomial.natDegree_modByMonic_lt q hm fun h1 ↦ by
      have h' := congrArg Polynomial.natDegree h1
      rw [hnd, Polynomial.natDegree_one] at h'; omega).trans_eq hnd
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
    AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 1 + 1)]; simp
  let v₂ : MvPolynomial (Fin 2) ex10LocalRing →ₐ[ex10LocalRing] A' :=
    aeval ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')]
  let x₂ : A' := algebraMap ex10LocalRing A' ex10LocalX2
  have hv_lin : v₂ (r.coeff 0) + v₂ (r.coeff 1) * (x₂ * θ₃) = 0 := by
    rw [hqr] at hx
    change ex10Stage1V θ₃ θ₄ (ex10Stage1Mk r) = 0 at hx
    rw [ex10Stage1V_mk, hr_eq] at hx
    simpa [v₂, x₂] using hx
  have hv_sq : v₂ (r.coeff 0 ^ 2 - r.coeff 1 ^ 2 * (C (ex10LocalX2 ^ 2) * X 0 * X 1)) = 0 := by
    have hv0 : v₂ (X 0) = (θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2 := by simp [v₂]
    have hv1 : v₂ (X 1) = (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A') := by simp [v₂]
    have hv01 : v₂ (X 0) * v₂ (X 1) = (θ₃ : A') ^ 2 := by
      rw [hv0, hv1]
      calc ((θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2) * ((θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A'))
          = (θ₃ : A') ^ 2 * ((θ₃ : A') * (↑(θ₃⁻¹) : A')) *
              ((θ₄ : A') * (↑(θ₄⁻¹) : A')) ^ 2 := by ring
        _ = (θ₃ : A') ^ 2 := by simp [Units.mul_inv]
    calc v₂ (r.coeff 0 ^ 2 - r.coeff 1 ^ 2 * (C (ex10LocalX2 ^ 2) * X 0 * X 1))
        = v₂ (r.coeff 0) ^ 2 - v₂ (r.coeff 1) ^ 2 * (x₂ ^ 2 * (v₂ (X 0) * v₂ (X 1))) := by
          simp only [map_sub, map_pow, map_mul]
          rw [aeval_C, show (algebraMap ex10LocalRing A') ex10LocalX2 = x₂ from rfl]; ring
      _ = 0 := by
          rw [hv01, show v₂ (r.coeff 0) = -(v₂ (r.coeff 1) * (x₂ * θ₃)) from
            eq_neg_of_add_eq_zero_left hv_lin]
          ring
  have hpoly_sq : r.coeff 0 ^ 2 = r.coeff 1 ^ 2 * (C (ex10LocalX2 ^ 2) * X 0 * X 1) :=
    sub_eq_zero.mp ((ex10_fin2_eval_inj θ₃ θ₄ halg) (hv_sq.trans (map_zero v₂).symm))
  have hr1 : r.coeff 1 = 0 := by
    by_contra hne
    let e := finSuccEquiv ex10LocalRing 1
    have he1 : e (r.coeff 1) ≠ 0 := fun h ↦ hne (e.injective (by simpa using h))
    have he0 : e (X 0) = Polynomial.X := by
      change finSuccEquiv ex10LocalRing 1 (X 0) = _; simp [finSuccEquiv_apply]
    have he1x : e (X 1) = Polynomial.C (X 0) := by
      change finSuccEquiv ex10LocalRing 1 (X 1) = _
      rw [finSuccEquiv_apply, eval₂Hom_X']; rfl
    have heC : e (C (ex10LocalX2 ^ 2)) = Polynomial.C (C (ex10LocalX2 ^ 2)) := by
      change finSuccEquiv ex10LocalRing 1 (C (ex10LocalX2 ^ 2)) = _
      simp [finSuccEquiv_apply]
    have he_eq : (e (r.coeff 0)) ^ 2 = (e (r.coeff 1)) ^ 2 *
        (Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 : MvPolynomial (Fin 1) ex10LocalRing) *
          Polynomial.X) := by
      have hc := congrArg e hpoly_sq
      rw [map_pow, map_mul, map_pow, map_mul, map_mul, heC, he0, he1x] at hc
      rw [hc, Polynomial.C_mul]; ring
    have hcc : (C (ex10LocalX2 ^ 2) * X 0 : MvPolynomial (Fin 1) ex10LocalRing) ≠ 0 := fun h0 ↦
      pow_ne_zero 2 ex10LocalX2_ne_zero (by simpa using congrArg (eval ![1]) h0)
    have hcx : (Polynomial.C (C (ex10LocalX2 ^ 2) * X 0 :
        MvPolynomial (Fin 1) ex10LocalRing) * Polynomial.X) ≠ 0 := fun h0 ↦ by
      have hc1 := congrArg (fun p : Polynomial (MvPolynomial (Fin 1) ex10LocalRing) ↦ p.coeff 1) h0
      rw [Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at hc1
      exact hcc hc1
    have hd := congrArg Polynomial.natDegree he_eq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 he1) hcx,
      Polynomial.natDegree_pow, Polynomial.natDegree_C_mul hcc, Polynomial.natDegree_X] at hd
    omega
  have hr0 : r.coeff 0 = 0 := by
    rw [hr1, zero_pow (by norm_num), zero_mul] at hpoly_sq
    exact eq_zero_of_pow_eq_zero hpoly_sq
  have hr_zero : r = 0 := by rw [hr_eq, hr0, hr1]; simp
  rw [hqr, hr_zero, map_zero]; rfl

/-- Injectivity of `ex10V : ex10Stage2Ring →ₐ[ex10LocalRing] A'` under algebraic independence of
`θ₃, θ₄` over `ex10LocalRing` (`main.tex:368`). -/
theorem ex10V_injective {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) (halg : AlgebraicIndependent ex10LocalRing ![(θ₃ : A'), (θ₄ : A')]) :
    Function.Injective (ex10V θ₃ θ₄) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  let u : ex10Stage1Ring := ex10Stage1Mk (Polynomial.C (C ex10LocalX2 * X 1) * Polynomial.X)
  let f₂ : Polynomial ex10Stage1Ring := Polynomial.X ^ 2 - Polynomial.C u
  have hm : f₂.Monic := Polynomial.monic_X_pow_sub_C u (by norm_num)
  have hnd : f₂.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C u
  let r := q %ₘ f₂
  have hqr : Ideal.Quotient.mk ex10Stage2Ideal q = Ideal.Quotient.mk ex10Stage2Ideal r := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    change q - r ∈ Ideal.span {f₂}; rw [Ideal.mem_span_singleton]
    exact ⟨q /ₘ f₂, by dsimp only [r]; nth_rw 1 [← Polynomial.modByMonic_add_div q f₂]; ring⟩
  have hrlt : r.natDegree < 2 :=
    (Polynomial.natDegree_modByMonic_lt q hm fun h1 ↦ by
      have h' := congrArg Polynomial.natDegree h1
      rw [hnd, Polynomial.natDegree_one] at h'; omega).trans_eq hnd
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
    AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 1 + 1)]; simp
  let x₂ : A' := algebraMap ex10LocalRing A' ex10LocalX2
  have hu_ev : ex10Stage1V θ₃ θ₄ u = (x₂ * θ₄) ^ 2 := by
    dsimp only [u]; rw [ex10Stage1V_mk]
    simp only [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X, Matrix.cons_val_one, x₂]
    calc algebraMap ex10LocalRing A' ex10LocalX2 *
          ((θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')) * (algebraMap ex10LocalRing A' ex10LocalX2 * θ₃)
        = (algebraMap ex10LocalRing A' ex10LocalX2 * θ₄) ^ 2 *
            ((θ₃ : A') * (↑(θ₃⁻¹) : A')) := by ring
      _ = (algebraMap ex10LocalRing A' ex10LocalX2 * θ₄) ^ 2 := by simp [Units.mul_inv]
  have hv_lin : ex10Stage1V θ₃ θ₄ (r.coeff 0) + ex10Stage1V θ₃ θ₄ (r.coeff 1) * (x₂ * θ₄) = 0 := by
    rw [hqr] at hx
    change ex10V θ₃ θ₄ (ex10Stage2Mk r) = 0 at hx
    rw [ex10V_mk, hr_eq] at hx
    simpa [x₂] using hx
  have hv_sq : ex10Stage1V θ₃ θ₄ (r.coeff 0 ^ 2 - r.coeff 1 ^ 2 * u) = 0 := by
    rw [map_sub, map_pow, map_mul, map_pow, hu_ev,
      show ex10Stage1V θ₃ θ₄ (r.coeff 0) = -(ex10Stage1V θ₃ θ₄ (r.coeff 1) * (x₂ * θ₄)) from
        eq_neg_of_add_eq_zero_left hv_lin]
    ring
  have hst1 : r.coeff 0 ^ 2 = r.coeff 1 ^ 2 * u :=
    sub_eq_zero.mp ((ex10Stage1V_injective θ₃ θ₄ halg) (hv_sq.trans (map_zero _).symm))
  have _ : IsDomain ex10Stage2Ring := ex10_stage2_isDomain
  let α₁ : ex10Stage2Ring := ex10Stage2Mk
    (Polynomial.C (r.coeff 0) - Polynomial.C (r.coeff 1) * Polynomial.X)
  let α₂ : ex10Stage2Ring := ex10Stage2Mk
    (Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X)
  have hprod : α₁ * α₂ = 0 := by
    have hx2 : ex10Stage2Mk (Polynomial.X ^ 2 : Polynomial ex10Stage1Ring) =
        ex10Stage2Mk (Polynomial.C u) :=
      sub_eq_zero.mp (by
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    have hsplit : (Polynomial.C (r.coeff 0) - Polynomial.C (r.coeff 1) * Polynomial.X) *
        (Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X) =
        Polynomial.C (r.coeff 0 ^ 2) - Polynomial.C (r.coeff 1 ^ 2) * Polynomial.X ^ 2 := by
      simp only [map_pow]; ring
    calc α₁ * α₂ = ex10Stage2Mk (Polynomial.C (r.coeff 0 ^ 2) -
          Polynomial.C (r.coeff 1 ^ 2) * Polynomial.X ^ 2) := by
          dsimp only [α₁, α₂]; rw [← map_mul, hsplit]
      _ = ex10Stage2Mk (Polynomial.C (r.coeff 0 ^ 2 - r.coeff 1 ^ 2 * u)) := by
          rw [map_sub, map_mul, hx2, ← map_mul, ← Polynomial.C_mul, ← map_sub ex10Stage2Mk,
            ← Polynomial.C_sub]
      _ = 0 := by rw [hst1, sub_self, Polynomial.C_0, map_zero]
  have hr1 : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod with hα | hα
    · have hdvd : f₂ ∣ Polynomial.C (r.coeff 0) - Polynomial.C (r.coeff 1) * Polynomial.X :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hα)
      have h0 : Polynomial.C (r.coeff 0) - Polynomial.C (r.coeff 1) * Polynomial.X = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        have hlt : (Polynomial.C (r.coeff 0) -
            Polynomial.C (r.coeff 1) * Polynomial.X).natDegree ≤ 1 := by compute_degree!
        omega
      simpa using congrArg (fun p : Polynomial ex10Stage1Ring ↦ -p.coeff 1) h0
    · have hdvd : f₂ ∣ Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hα)
      have h0 : Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        have hlt : (Polynomial.C (r.coeff 0) +
            Polynomial.C (r.coeff 1) * Polynomial.X).natDegree ≤ 1 := by compute_degree!
        omega
      simpa using congrArg (fun p : Polynomial ex10Stage1Ring ↦ p.coeff 1) h0
  have hr0 : r.coeff 0 = 0 := by
    rw [hr1, zero_pow (by norm_num), zero_mul] at hst1
    exact eq_zero_of_pow_eq_zero hst1
  have hr_zero : r = 0 := by rw [hr_eq, hr0, hr1]; simp
  rw [hqr, hr_zero, map_zero]; rfl

/-- Injectivity of `ex10BV : ex10B →ₐ[ex10LocalRing] A'` under algebraic independence of `θ₃, θ₄`
(`main.tex:368`). -/
theorem ex10BV_injective {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) (halg : AlgebraicIndependent ex10LocalRing ![(θ₃ : A'), (θ₄ : A')]) :
    Function.Injective (ex10BV θ₃ θ₄) := by
  have hcomp := ex10BV_comp_equiv (A' := A') θ₃ θ₄
  intro a b hab
  obtain ⟨a, rfl⟩ := ex10Stage2EquivB.surjective a
  obtain ⟨b, rfl⟩ := ex10Stage2EquivB.surjective b
  exact congrArg ex10Stage2EquivB (ex10V_injective θ₃ θ₄ halg (by simpa [← hcomp] using hab))

end Ex10MorphismAndInjectivity

section Ex10ExtensionB1

/-- Defining ideal `(f₁, f₂, -x₂² + 4Y₃Y₄Y₅)` of `B₁ = B[Y₅]/(-x₂² + M Y₅)` (`main.tex:369`). -/
@[expose] noncomputable def ex10B₁Ideal : Ideal (MvPolynomial (Fin 5) ex10LocalRing) :=
  Ideal.span {X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1,
    X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2,
    -C (ex10LocalX2 ^ 2) + (4 * X 2 * X 3) * X 4}

/-- Extended `A`-algebra `B₁ = B[Y₅] / (-x₂² + 4Y₃Y₄ Y₅)` (`main.tex:369`). -/
@[expose] noncomputable def ex10B₁ : Type :=
  MvPolynomial (Fin 5) ex10LocalRing ⧸ ex10B₁Ideal

/-- Commutative ring structure on `ex10B₁`. -/
noncomputable instance instCommRingEx10B₁ : CommRing ex10B₁ :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 5) ex10LocalRing ⧸ ex10B₁Ideal))

/-- `ex10LocalRing`-algebra structure on `ex10B₁`. -/
noncomputable instance instAlgebraEx10LocalEx10B₁ : Algebra ex10LocalRing ex10B₁ :=
  inferInstanceAs (Algebra ex10LocalRing (MvPolynomial (Fin 5) ex10LocalRing ⧸ ex10B₁Ideal))

/-- Canonical `A`-algebra map `ex10B →ₐ[ex10LocalRing] ex10B₁` (`main.tex:369`). -/
noncomputable def ex10BToB₁ : ex10B →ₐ[ex10LocalRing] ex10B₁ :=
  (Ideal.Quotient.liftₐ ex10RelIdealB
    ((Ideal.Quotient.mkₐ ex10LocalRing ex10B₁Ideal).comp (rename Fin.castSucc)) fun p hp ↦ by
      change Ideal.Quotient.mk ex10B₁Ideal (rename Fin.castSucc p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Submodule.span_induction (by
        rintro q (rfl | rfl)
        · rw [show rename Fin.castSucc (X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1) =
              X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1 by simp]
          exact Ideal.subset_span (Or.inl rfl)
        · rw [show rename Fin.castSucc (X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2) =
              X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2 by simp]
          exact Ideal.subset_span (Or.inr (Or.inl rfl)))
        (by rw [map_zero]; exact ex10B₁Ideal.zero_mem)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact ex10B₁Ideal.add_mem ha hb)
        (fun r _ _ ha ↦ by rw [smul_eq_mul, map_mul]; exact ex10B₁Ideal.mul_mem_left _ ha) hp :
      (MvPolynomial (Fin 4) ex10LocalRing ⧸ ex10RelIdealB) →ₐ[ex10LocalRing] ex10B₁)

/-- `4` is a unit in `ex10LocalRing`. -/
theorem ex10Local_isUnit_four : IsUnit (4 : ex10LocalRing) := by
  simpa only [map_ofNat] using
    (algebraMap ℚ ex10LocalRing).isUnit_map (show IsUnit (4 : ℚ) by norm_num)

/-- Extended morphism `v₁ : ex10B₁ →ₐ[A] A'` sending `Y₅ ↦ (4 θ₃ θ₄)⁻¹` (`main.tex:369`). -/
@[expose] noncomputable def ex10V₁ {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) : ex10B₁ →ₐ[ex10LocalRing] A' :=
  let x₂ : A' := algebraMap ex10LocalRing A' ex10LocalX2
  let u₄ : A'ˣ := Units.map (algebraMap ex10LocalRing A').toMonoidHom ex10Local_isUnit_four.unit
  let y₅ : A' := (↑(u₄⁻¹) : A') * (↑(θ₃⁻¹) : A') * (↑(θ₄⁻¹) : A')
  let y : Fin 5 → A' :=
    ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A'), x₂ * θ₃, x₂ * θ₄, y₅]
  Ideal.Quotient.liftₐ ex10B₁Ideal (aeval y) fun p hp ↦ by
    change aeval y p = 0
    have hu4_val : (u₄ : A') = 4 := by
      change (algebraMap ex10LocalRing A') (ex10Local_isUnit_four.unit : ex10LocalRing) = 4
      rw [ex10Local_isUnit_four.unit_spec, map_ofNat]
    refine Submodule.span_induction (by
      rintro q (rfl | rfl | rfl)
      · simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
        calc (x₂ * θ₃) ^ 2 - x₂ ^ 2 * ((θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2) *
              ((θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A'))
            = x₂ ^ 2 * (θ₃ : A') ^ 2 - x₂ ^ 2 * ((θ₃ : A') ^ 2 *
                ((θ₃ : A') * (↑(θ₃⁻¹) : A')) * ((θ₄ : A') * (↑(θ₄⁻¹) : A')) ^ 2) := by ring
          _ = 0 := by simp [Units.mul_inv]
      · simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, y, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three]
        calc (x₂ * θ₄) ^ 2 - x₂ * ((θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A')) * (x₂ * θ₃)
            = x₂ ^ 2 * (θ₄ : A') ^ 2 -
                x₂ ^ 2 * (θ₄ : A') ^ 2 * ((θ₃ : A') * (↑(θ₃⁻¹) : A')) := by ring
          _ = 0 := by simp [Units.mul_inv]
      · simp only [map_add, map_neg, map_mul, map_pow, map_ofNat, aeval_C, aeval_X, y,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
        calc -(x₂ ^ 2) + 4 * (x₂ * θ₃) * (x₂ * θ₄) * y₅
            = -(x₂ ^ 2) + x₂ ^ 2 * (((u₄ : A') * (↑(u₄⁻¹) : A')) *
                ((θ₃ : A') * (↑(θ₃⁻¹) : A')) * ((θ₄ : A') * (↑(θ₄⁻¹) : A'))) := by
              simp only [y₅, hu4_val]; ring
          _ = 0 := by simp [Units.mul_inv])
      (by simp) (fun _ _ _ _ ha hb ↦ by simp_all) (fun r _ _ ha ↦ by simp_all) hp

/-- Action of `ex10V₁` on quotient classes in `ex10B₁`. -/
theorem ex10V₁_mk {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A'] (θ₃ θ₄ : A'ˣ)
    (p : MvPolynomial (Fin 5) ex10LocalRing) :
    ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal p) =
      aeval ![(θ₃ : A') ^ 3 * (↑(θ₄⁻¹) : A') ^ 2, (θ₄ : A') ^ 2 * (↑(θ₃⁻¹) : A'),
        algebraMap ex10LocalRing A' ex10LocalX2 * θ₃,
        algebraMap ex10LocalRing A' ex10LocalX2 * θ₄,
        (↑((Units.map (algebraMap ex10LocalRing A').toMonoidHom
            ex10Local_isUnit_four.unit)⁻¹) : A') * (↑(θ₃⁻¹) : A') * (↑(θ₄⁻¹) : A')] p := rfl

/-- `ex10V₁` maps `Y₅` to `(4 θ₃ θ₄)⁻¹` (`main.tex:369`). -/
theorem ex10V₁_Y5 {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A'] (θ₃ θ₄ : A'ˣ) :
    4 * (θ₃ : A') * (θ₄ : A') * ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4)) = 1 := by
  let u₄ : A'ˣ := Units.map (algebraMap ex10LocalRing A').toMonoidHom ex10Local_isUnit_four.unit
  have hu4_val : (u₄ : A') = 4 := by
    change (algebraMap ex10LocalRing A') (ex10Local_isUnit_four.unit : ex10LocalRing) = 4
    rw [ex10Local_isUnit_four.unit_spec, map_ofNat]
  rw [ex10V₁_mk]; simp only [aeval_X, Matrix.cons_val_four]
  calc 4 * (θ₃ : A') * (θ₄ : A') * ((↑(u₄⁻¹) : A') * (↑(θ₃⁻¹) : A') * (↑(θ₄⁻¹) : A'))
      = ((u₄ : A') * (↑(u₄⁻¹) : A')) * ((θ₃ : A') * (↑(θ₃⁻¹) : A')) *
          ((θ₄ : A') * (↑(θ₄⁻¹) : A')) := by rw [hu4_val]; ring
    _ = 1 := by simp [Units.mul_inv]

/-- `ex10V₁ : ex10B₁ →ₐ[A] A'` extends `ex10BV : ex10B →ₐ[A] A'` along `ex10BToB₁`
(`main.tex:369`). -/
theorem ex10V₁_comp_ex10BToB₁ {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) :
    (ex10V₁ θ₃ θ₄).comp ex10BToB₁ = ex10BV θ₃ θ₄ := by
  ext b; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex10RelIdealB) b
  refine AlgHom.congr_fun
    (show ((ex10V₁ θ₃ θ₄).comp ex10BToB₁).comp (Ideal.Quotient.mkₐ ex10LocalRing ex10RelIdealB) =
        (ex10BV θ₃ θ₄).comp (Ideal.Quotient.mkₐ ex10LocalRing ex10RelIdealB) from
      MvPolynomial.algHom_ext fun k ↦ by
        change ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (rename Fin.castSucc (X k))) =
          ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (X k))
        rw [rename_X, ex10V₁_mk, ex10BV_mk]
        fin_cases k <;> simp) p

/-- In `ex10B₁`, `P = (4Y₃Y₄)² Y₅² ∈ H_{B₁/A}` and `x₂⁴ = v₁(P) ∈ A` (`main.tex:369`). -/
theorem ex10B₁_P_mem_elkikIdeal {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) :
    let P : MvPolynomial (Fin 5) ex10LocalRing := (4 * X 2 * X 3) ^ 2 * X 4 ^ 2
    Ideal.Quotient.mk ex10B₁Ideal P ∈ elkikIdeal ex10LocalRing ex10B₁Ideal ∧
      (Ideal.Quotient.mk ex10B₁Ideal (C (ex10LocalX2 ^ 4)) : ex10B₁) =
        Ideal.Quotient.mk ex10B₁Ideal P ∧
      ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal P) =
        algebraMap ex10LocalRing A' (ex10LocalX2 ^ 4) := by
  intro P
  let g₁ : MvPolynomial (Fin 5) ex10LocalRing := X 2 ^ 2 - C (ex10LocalX2 ^ 2) * X 0 * X 1
  let g₂ : MvPolynomial (Fin 5) ex10LocalRing := X 3 ^ 2 - C ex10LocalX2 * X 1 * X 2
  let g₃ : MvPolynomial (Fin 5) ex10LocalRing := -C (ex10LocalX2 ^ 2) + (4 * X 2 * X 3) * X 4
  let f : Fin 3 → ex10B₁Ideal :=
    ![⟨g₁, Ideal.subset_span (Or.inl rfl)⟩,
      ⟨g₂, Ideal.subset_span (Or.inr (Or.inl rfl))⟩,
      ⟨g₃, Ideal.subset_span (Or.inr (Or.inr rfl))⟩]
  let σ : Fin 3 ↪ Fin 5 := ⟨![2, 3, 4], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hM : Matrix.det (Matrix.of fun i j : Fin 3 ↦ pderiv (σ j) (f i).1) =
      (4 * X 2 * X 3) ^ 2 := by
    have hmat : (Matrix.of fun i j : Fin 3 ↦ pderiv (σ j) (f i).1) =
        Matrix.of ![![2 * X 2, 0, 0], ![-C ex10LocalX2 * X 1, 2 * X 3, 0],
          ![4 * X 3 * X 4, 4 * X 2 * X 4, 4 * X 2 * X 3]] := Matrix.ext fun i j ↦ by
      have hp4 (k : Fin 5) : pderiv k (4 : MvPolynomial (Fin 5) ex10LocalRing) = 0 := by
        rw [← map_ofNat C 4, pderiv_C]
      have hg₁ : (f 0).1 = g₁ := rfl
      have hg₂ : (f 1).1 = g₂ := rfl
      have hg₃ : (f 2).1 = g₃ := rfl
      have hσ0 : σ 0 = 2 := rfl; have hσ1 : σ 1 = 3 := rfl; have hσ2 : σ 2 = 4 := rfl
      fin_cases i <;> fin_cases j <;>
        simp [hg₁, hg₂, hg₃, g₁, g₂, g₃, hσ0, hσ1, hσ2, pderiv_X, hp4] <;> ring
    rw [hmat, Matrix.det_fin_three]; simp; ring
  have hsp : Ideal.span (Set.range fun i ↦ (f i).1) = ex10B₁Ideal := by
    refine le_antisymm
      (Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ by
        fin_cases i
        · exact Ideal.subset_span (Or.inl rfl)
        · exact Ideal.subset_span (Or.inr (Or.inl rfl))
        · exact Ideal.subset_span (Or.inr (Or.inr rfl)))
      (Ideal.span_le.mpr ?_)
    rintro p (rfl | rfl | rfl)
    · exact Ideal.subset_span ⟨0, rfl⟩
    · exact Ideal.subset_span ⟨1, rfl⟩
    · exact Ideal.subset_span ⟨2, rfl⟩
  have hN : (1 : MvPolynomial (Fin 5) ex10LocalRing) ∈
      (Ideal.span (Set.range fun i ↦ (f i).1)).colon ex10B₁Ideal := by
    rw [Submodule.mem_colon, hsp]; intro p hp; simpa using hp
  have hM_mem : Ideal.Quotient.mk ex10B₁Ideal ((4 * X 2 * X 3) ^ 2) ∈
      elkikIdeal ex10LocalRing ex10B₁Ideal := by
    rw [← hM, ← mul_one (Matrix.det _)]
    exact Ideal.le_radical (Ideal.mem_map_of_mem _
      (minor_mul_colon_mem_elkikJacobianPolyIdeal (by omega) f (σ : Fin 3 → Fin 5) hN))
  have hP_mem : Ideal.Quotient.mk ex10B₁Ideal P ∈ elkikIdeal ex10LocalRing ex10B₁Ideal := by
    change Ideal.Quotient.mk ex10B₁Ideal ((4 * X 2 * X 3) ^ 2 * X 4 ^ 2) ∈ _
    rw [map_mul]
    exact (elkikIdeal ex10LocalRing ex10B₁Ideal).mul_mem_right _ hM_mem
  have hdeq : (Ideal.Quotient.mk ex10B₁Ideal (C (ex10LocalX2 ^ 4)) : ex10B₁) =
      Ideal.Quotient.mk ex10B₁Ideal P := by
    have hrel : Ideal.Quotient.mk ex10B₁Ideal (C (ex10LocalX2 ^ 2)) =
        Ideal.Quotient.mk ex10B₁Ideal ((4 * X 2 * X 3) * X 4) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      rw [show (C (ex10LocalX2 ^ 2) - 4 * X 2 * X 3 * X 4 :
          MvPolynomial (Fin 5) ex10LocalRing) = -g₃ by simp [g₃]; ring]
      exact ex10B₁Ideal.neg_mem (Ideal.subset_span (Or.inr (Or.inr rfl)))
    calc (Ideal.Quotient.mk ex10B₁Ideal (C (ex10LocalX2 ^ 4)) : ex10B₁)
        = Ideal.Quotient.mk ex10B₁Ideal (C (ex10LocalX2 ^ 2) ^ 2) := by
          rw [show (ex10LocalX2 ^ 4 : ex10LocalRing) = (ex10LocalX2 ^ 2) ^ 2 by ring, map_pow]
      _ = Ideal.Quotient.mk ex10B₁Ideal (C (ex10LocalX2 ^ 2)) ^ 2 := map_pow _ _ 2
      _ = Ideal.Quotient.mk ex10B₁Ideal ((4 * X 2 * X 3) * X 4) ^ 2 := congrArg (· ^ 2) hrel
      _ = Ideal.Quotient.mk ex10B₁Ideal P := by rw [← map_pow, mul_pow]
  refine ⟨hP_mem, hdeq, ?_⟩
  rw [← hdeq]
  change ex10V₁ θ₃ θ₄ (algebraMap ex10LocalRing ex10B₁ (ex10LocalX2 ^ 4)) = _
  exact (ex10V₁ θ₃ θ₄).commutes _

/-- Disproof of the printed identity `v(M) = x₂² y₅` at `main.tex:369` (Example 11):
for `M = 4 Y₃ Y₄` and `y₅ = v₁(Y₅) = (4 θ₃ θ₄)⁻¹`, one has `v(M) = 4 θ₃ θ₄ x₂²` and
`x₂² = v(M) y₅` (matching `v₁(-x₂² + M Y₅) = 0`), whereas `v(M) ≠ x₂² y₅` whenever
`((4 θ₃ θ₄)² - 1) x₂² ≠ 0`. -/
theorem ex10_printed_vM_ne_x2sq_y5 {A' : Type*} [CommRing A'] [Algebra ex10LocalRing A']
    (θ₃ θ₄ : A'ˣ) :
    ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (4 * X 2 * X 3)) =
      4 * (θ₃ : A') * (θ₄ : A') * algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) ∧
      algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) =
        ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (4 * X 2 * X 3)) *
          ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4)) ∧
      ((((4 * (θ₃ : A') * (θ₄ : A')) ^ 2 - 1) *
          algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) ≠ 0) →
        ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (4 * X 2 * X 3)) ≠
          algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) *
            ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4))) := by
  have hvM : ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (4 * X 2 * X 3)) =
      4 * (θ₃ : A') * (θ₄ : A') * algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) := by
    rw [ex10BV_mk]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_mul, aeval_ofNat, aeval_X,
      Matrix.cons_val, map_pow]
    ring
  have hy5 :
      4 * (θ₃ : A') * (θ₄ : A') * ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4)) = 1 :=
    ex10V₁_Y5 θ₃ θ₄
  have hx2sq : algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) =
      ex10BV θ₃ θ₄ (Ideal.Quotient.mk ex10RelIdealB (4 * X 2 * X 3)) *
        ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4)) := by
    rw [hvM]
    calc algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2)
        = 1 * algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) := (one_mul _).symm
      _ = (4 * (θ₃ : A') * (θ₄ : A') *
            ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4))) *
            algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) := by rw [hy5]
      _ = (4 * (θ₃ : A') * (θ₄ : A') * algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2)) *
            ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4)) := by ring
  refine ⟨hvM, hx2sq, fun hne heq ↦ hne ?_⟩
  rw [hvM] at heq
  calc ((4 * (θ₃ : A') * (θ₄ : A')) ^ 2 - 1) * algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2)
      = (4 * (θ₃ : A') * (θ₄ : A')) *
          (4 * (θ₃ : A') * (θ₄ : A') * algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2)) -
          algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) := by ring
    _ = (4 * (θ₃ : A') * (θ₄ : A')) *
          (algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) *
            ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4))) -
          algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) := by rw [heq]
    _ = (4 * (θ₃ : A') * (θ₄ : A') * ex10V₁ θ₃ θ₄ (Ideal.Quotient.mk ex10B₁Ideal (X 4))) *
          algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) -
          algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) := by ring
    _ = 1 * algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) -
          algebraMap ex10LocalRing A' (ex10LocalX2 ^ 2) := by rw [hy5]
    _ = 0 := by ring

end Ex10ExtensionB1

end Papers.arxiv_1508_05511
