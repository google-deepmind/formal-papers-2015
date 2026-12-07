module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songbo Hou, "Quasi-convergence of the Ricci
   flow on locally homogeneous closed 4-manifolds", arXiv:1501.00793,
   https://arxiv.org/abs/1501.00793. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Simply Connected 4-Dimensional Unimodular Lie Groups for Classes A7, A8, and A9

This module constructs the concrete, simply connected, smooth 4-dimensional unimodular Lie group
carriers, Lie algebra bases, structure constants, and unimodularity instances in Lean under
standard Lean axioms for the non-abelian nilpotent-extension and semisimple-product geometries
Songbo Hou, *Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
(`arXiv:1501.00793v2`):

1. **Heisenberg semidirect extensions $\mathbb{R} \ltimes_B \mathrm{Nil}^3$**
   (`HeisenbergSemidirectR B`): for any traceless continuous linear operator `B` on
   `E2 = EuclideanSpace ℝ (Fin 2)` (`[IsTraceless2 B]`), `t ↦ NormedSpace.exp (t • B)` preserves
   the planar symplectic form `sympForm2`, endowing `ℝ × E2 × ℝ` with a real-analytic (and smooth)
   simply connected unimodular Lie group structure with Lie bracket
   `⁅(τ₁, u₁, ζ₁), (τ₂, u₂, ζ₂)⁆ = (0, τ₁ • B u₂ - τ₂ • B u₁, -sympForm2 u₁ u₂)`.
   - **Class A7 (`U3I0`, `GroupA7`)**: `opA7` swaps `e₀` and `e₁`, giving canonical basis `basisA7`
     with `⁅X₀, X₁⁆ = X₂`, `⁅X₀, X₂⁆ = X₁`, `⁅X₁, X₂⁆ = -X₃`, and central `X₃`.
   - **Class A8 (`U3I2`, `GroupA8`)**: `opA8` sends `e₀ ↦ e₁` and `e₁ ↦ -e₀`, giving canonical
     basis `basisA8` with `⁅X₀, X₁⁆ = X₂`, `⁅X₀, X₂⁆ = -X₁`, `⁅X₁, X₂⁆ = -X₃`, and central `X₃`.
2. **Global universal cover $\widetilde{\mathrm{SL}}_2(\mathbb{R})$ (`SL2Cover`) and Class A9
   (`U3S1`, `GroupA9`)**: global Bargmann polar coordinates `(x, y, θ)` on `(ℝ × ℝ) × ℝ` without
   branch cuts, proved associative by lifting the `SU(1, 1)` matrix homomorphism along contractible
   rays, together with the 4-dimensional product Lie group `GroupA9` and canonical basis `basisA9`
   satisfying `⁅X₀, X₁⁆ = -X₂`, `⁅X₁, X₂⁆ = X₀`, `⁅X₂, X₀⁆ = X₁`, and central `X₃`.

## Main declarations

* `Papers.«arxiv-1501.00793».E2`, `Papers.«arxiv-1501.00793».sympForm2`,
  `Papers.«arxiv-1501.00793».IsTraceless2`, `Papers.«arxiv-1501.00793».sympForm2_exp_eq`.
* `Papers.«arxiv-1501.00793».HeisenbergSemidirectR`, `Papers.«arxiv-1501.00793».I4Heis`,
  `Papers.«arxiv-1501.00793».heisBasis4`.
* `Papers.«arxiv-1501.00793».opA7`, `Papers.«arxiv-1501.00793».GroupA7`,
  `Papers.«arxiv-1501.00793».basisA7`, `Papers.«arxiv-1501.00793».a7StructConst`.
* `Papers.«arxiv-1501.00793».opA8`, `Papers.«arxiv-1501.00793».GroupA8`,
  `Papers.«arxiv-1501.00793».basisA8`, `Papers.«arxiv-1501.00793».a8StructConst`.
* `Papers.«arxiv-1501.00793».sl2Rho`, `Papers.«arxiv-1501.00793».SL2Cover`,
  `Papers.«arxiv-1501.00793».GroupA9`, `Papers.«arxiv-1501.00793».I4A9`,
  `Papers.«arxiv-1501.00793».basisA9`, `Papers.«arxiv-1501.00793».a9StructConst`.

## Source correspondence

* Section 1 (`arXiv:1501.00793v2`, Category A unimodular Lie group setup) and
  Sections 8–10 (`A7` / `U3I0`, `A8` / `U3I2`, `A9` / `U3S1`): underlying simply connected
  4-dimensional unimodular Lie group models and characteristic Lie algebra frames.

## Formalization Notes

None.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_1501_00793

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Symplectic Plane, Traceless Operators, and `HeisenbergSemidirectR` -/

/-- The 2-dimensional Euclidean plane `ℝ²` carrying the horizontal Heisenberg directions. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
/-- Model with corners `𝓘(ℝ, ℝ × E2 × ℝ)` for 4-dimensional Heisenberg semidirect extensions. -/
abbrev I4Heis : ModelWithCorners ℝ (ℝ × E2 × ℝ) (ℝ × E2 × ℝ) := 𝓘(ℝ, ℝ × E2 × ℝ)
/-- Standard symplectic area form `(u, w) ↦ u₀ w₁ - u₁ w₀` on `E2`. -/
def sympForm2 (u w : E2) : ℝ := u 0 * w 1 - u 1 * w 0

theorem sympForm2_def (u w : E2) : sympForm2 u w = u 0 * w 1 - u 1 * w 0 := by rfl
@[simp, grind =] theorem sympForm2_apply (u w : E2) :
    sympForm2 u w = u 0 * w 1 - u 1 * w 0 := by rfl
theorem sympForm2_zero_left (w : E2) : sympForm2 0 w = 0 := by simp [sympForm2]
theorem sympForm2_zero_right (u : E2) : sympForm2 u 0 = 0 := by simp [sympForm2]
theorem sympForm2_self (u : E2) : sympForm2 u u = 0 := by simp [sympForm2]; ring
theorem sympForm2_swap (u w : E2) : sympForm2 w u = -sympForm2 u w := by simp [sympForm2]; ring
theorem sympForm2_neg_left (u w : E2) : sympForm2 (-u) w = -sympForm2 u w := by
  simp [sympForm2]; ring
theorem sympForm2_neg_right (u w : E2) : sympForm2 u (-w) = -sympForm2 u w := by
  simp [sympForm2]; ring
theorem sympForm2_add_left (u₁ u₂ w : E2) :
    sympForm2 (u₁ + u₂) w = sympForm2 u₁ w + sympForm2 u₂ w := by simp [sympForm2]; ring
theorem sympForm2_add_right (u w₁ w₂ : E2) :
    sympForm2 u (w₁ + w₂) = sympForm2 u w₁ + sympForm2 u w₂ := by simp [sympForm2]; ring

private def e2Basis0 : E2 := EuclideanSpace.single 0 1
private def e2Basis1 : E2 := EuclideanSpace.single 1 1

private theorem e2_eq_linear_comb (x : E2) : x = x 0 • e2Basis0 + x 1 • e2Basis1 := by
  ext i; fin_cases i <;> simp [e2Basis0, e2Basis1, EuclideanSpace.single]

/-- Predicate asserting that `B : E2 →L[ℝ] E2` has trace zero in the standard basis `(e₀, e₁)`. -/
class IsTraceless2 (B : E2 →L[ℝ] E2) : Prop where
  /-- Vanishing of the diagonal sum `B e₀ 0 + B e₁ 1`. -/
  trace_eq_zero : B (EuclideanSpace.single 0 1) 0 + B (EuclideanSpace.single 1 1) 1 = 0

@[simp, grind =] theorem isTraceless2_iff (B : E2 →L[ℝ] E2) :
    IsTraceless2 B ↔ B (EuclideanSpace.single 0 1) 0 + B (EuclideanSpace.single 1 1) 1 = 0 :=
  ⟨fun h ↦ h.trace_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Infinitesimal symplectic invariance: a traceless operator on `E2` is skew-adjoint for
`sympForm2`. -/
theorem sympForm2_apply_add_of_isTraceless2 (B : E2 →L[ℝ] E2) [hB : IsTraceless2 B] (x y : E2) :
    sympForm2 (B x) y + sympForm2 x (B y) = 0 := by
  have hx : B x = x 0 • B e2Basis0 + x 1 • B e2Basis1 := by
    conv_lhs => rw [e2_eq_linear_comb x]; rw [map_add, map_smul, map_smul]
  have hy : B y = y 0 • B e2Basis0 + y 1 • B e2Basis1 := by
    conv_lhs => rw [e2_eq_linear_comb y]; rw [map_add, map_smul, map_smul]
  have hid : sympForm2 (B x) y + sympForm2 x (B y) =
      (B e2Basis0 0 + B e2Basis1 1) * sympForm2 x y := by
    simp only [sympForm2_apply, hx, hy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hid, show B e2Basis0 0 + B e2Basis1 1 = 0 from hB.trace_eq_zero, zero_mul]

private theorem expOp_comm_apply (B : E2 →L[ℝ] E2) (s : ℝ) (u : E2) :
    TauCeti.SemidirectProdR.expOp B s (B u) = B (TauCeti.SemidirectProdR.expOp B s u) := by
  have hadd : HasDerivAt (fun r : ℝ ↦ r + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const s
  have h1 := ((TauCeti.SemidirectProdR.hasDerivAt_expOp_apply B u (0 + s)).hasFDerivAt.comp
    (0 : ℝ) hadd.hasFDerivAt).hasDerivAt
  have h1' : HasDerivAt (fun r : ℝ ↦ TauCeti.SemidirectProdR.expOp B (r + s) u)
      (TauCeti.SemidirectProdR.expOp B s (B u)) 0 := by
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp [zero_add]
  have h2 : HasDerivAt (fun r : ℝ ↦ TauCeti.SemidirectProdR.expOp B (r + s) u)
      (B (TauCeti.SemidirectProdR.expOp B s u)) 0 := by
    rw [show (fun r : ℝ ↦ TauCeti.SemidirectProdR.expOp B (r + s) u) =
        fun r : ℝ ↦ TauCeti.SemidirectProdR.expOp B r (TauCeti.SemidirectProdR.expOp B s u) from
      funext fun r ↦ TauCeti.SemidirectProdR.expOp_apply_add B r s u]
    have h0 := TauCeti.SemidirectProdR.hasDerivAt_expOp_apply B
      (TauCeti.SemidirectProdR.expOp B s u) 0
    rwa [TauCeti.SemidirectProdR.expOp_zero, one_apply_eq_self] at h0
  exact h1'.unique h2

/-- Symplectic invariance of `NormedSpace.exp (t • B)` for traceless `B : E2 →L[ℝ] E2`. -/
theorem sympForm2_exp_eq (B : E2 →L[ℝ] E2) [IsTraceless2 B] (t : ℝ) (u w : E2) :
    sympForm2 (NormedSpace.exp (t • B) u) (NormedSpace.exp (t • B) w) = sympForm2 u w := by
  let φ : ℝ → ℝ := fun s ↦
    sympForm2 (TauCeti.SemidirectProdR.expOp B s u) (TauCeti.SemidirectProdR.expOp B s w)
  have hderiv : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have cd (x : E2) (i : Fin 2) :
        HasDerivAt (fun r : ℝ ↦ (TauCeti.SemidirectProdR.expOp B r x) i)
          ((TauCeti.SemidirectProdR.expOp B s (B x)) i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
        (TauCeti.SemidirectProdR.hasDerivAt_expOp_apply B x s)
    refine (((cd u 0).fun_mul (cd w 1)).fun_sub ((cd u 1).fun_mul (cd w 0))).congr_deriv ?_
    simp only [expOp_comm_apply]
    have htr := sympForm2_apply_add_of_isTraceless2 B
      (TauCeti.SemidirectProdR.expOp B s u) (TauCeti.SemidirectProdR.expOp B s w)
    simp only [sympForm2_apply] at htr; linarith
  simpa [φ, TauCeti.SemidirectProdR.expOp_def] using
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0

/-- The simply connected 4-dimensional solvable Lie group `ℝ ⋉_B Nil³` on `ℝ × E2 × ℝ`. -/
def HeisenbergSemidirectR (_B : E2 →L[ℝ] E2) : Type := ℝ × E2 × ℝ

namespace HeisenbergSemidirectR

variable {B : E2 →L[ℝ] E2}

/-- Global coordinate equivalence `HeisenbergSemidirectR B ≃ ℝ × E2 × ℝ`. -/
def toProd (B : E2 →L[ℝ] E2) : HeisenbergSemidirectR B ≃ ℝ × E2 × ℝ := Equiv.refl _
/-- Construct a point `(t, v, z)` of `HeisenbergSemidirectR B`. -/
def mk (t : ℝ) (v : E2) (z : ℝ) : HeisenbergSemidirectR B := (toProd B).symm (t, v, z)
/-- First (`ℝ`-extension) coordinate of `p : HeisenbergSemidirectR B`. -/
def t (p : HeisenbergSemidirectR B) : ℝ := (toProd B p).1
/-- Horizontal plane coordinate `v ∈ E2` of `p : HeisenbergSemidirectR B`. -/
def v (p : HeisenbergSemidirectR B) : E2 := (toProd B p).2.1
/-- Central Heisenberg coordinate `z ∈ ℝ` of `p : HeisenbergSemidirectR B`. -/
def z (p : HeisenbergSemidirectR B) : ℝ := (toProd B p).2.2

theorem mk_def (t₀ : ℝ) (v₀ : E2) (z₀ : ℝ) :
    mk (B := B) t₀ v₀ z₀ = (toProd B).symm (t₀, v₀, z₀) := by rfl
theorem t_def (p : HeisenbergSemidirectR B) : p.t = (toProd B p).1 := by rfl
theorem v_def (p : HeisenbergSemidirectR B) : p.v = (toProd B p).2.1 := by rfl
theorem z_def (p : HeisenbergSemidirectR B) : p.z = (toProd B p).2.2 := by rfl
@[simp, grind =] theorem t_mk (t₀ : ℝ) (v₀ : E2) (z₀ : ℝ) : (mk (B := B) t₀ v₀ z₀).t = t₀ := by rfl
@[simp, grind =] theorem v_mk (t₀ : ℝ) (v₀ : E2) (z₀ : ℝ) : (mk (B := B) t₀ v₀ z₀).v = v₀ := by rfl
@[simp, grind =] theorem z_mk (t₀ : ℝ) (v₀ : E2) (z₀ : ℝ) : (mk (B := B) t₀ v₀ z₀).z = z₀ := by rfl
@[simp, grind =] theorem toProd_mk (t₀ : ℝ) (v₀ : E2) (z₀ : ℝ) :
    toProd B (mk (B := B) t₀ v₀ z₀) = (t₀, v₀, z₀) := by rfl
@[simp, grind =] theorem t_toProd_symm (x : ℝ × E2 × ℝ) : ((toProd B).symm x).t = x.1 := by rfl
@[simp, grind =] theorem v_toProd_symm (x : ℝ × E2 × ℝ) : ((toProd B).symm x).v = x.2.1 := by rfl
@[simp, grind =] theorem z_toProd_symm (x : ℝ × E2 × ℝ) : ((toProd B).symm x).z = x.2.2 := by rfl

@[ext] theorem ext {p q : HeisenbergSemidirectR B} (ht : p.t = q.t) (hv : p.v = q.v)
    (hz : p.z = q.z) : p = q := (toProd B).injective (Prod.ext ht (Prod.ext hv hz))
@[simp, grind =] theorem mk_t_v_z (p : HeisenbergSemidirectR B) : mk p.t p.v p.z = p :=
  ext rfl rfl rfl

instance : TopologicalSpace (HeisenbergSemidirectR B) :=
  inferInstanceAs (TopologicalSpace (ℝ × E2 × ℝ))
instance : T2Space (HeisenbergSemidirectR B) := inferInstanceAs (T2Space (ℝ × E2 × ℝ))
instance : ContractibleSpace (HeisenbergSemidirectR B) :=
  inferInstanceAs (ContractibleSpace (ℝ × E2 × ℝ))
instance : SimplyConnectedSpace (HeisenbergSemidirectR B) :=
  SimplyConnectedSpace.ofContractible (HeisenbergSemidirectR B)
instance : LocallyCompactSpace (HeisenbergSemidirectR B) :=
  inferInstanceAs (LocallyCompactSpace (ℝ × E2 × ℝ))
instance : ChartedSpace (ℝ × E2 × ℝ) (HeisenbergSemidirectR B) :=
  inferInstanceAs (ChartedSpace (ℝ × E2 × ℝ) (ℝ × E2 × ℝ))
instance : IsManifold I4Heis ω (HeisenbergSemidirectR B) :=
  inferInstanceAs (IsManifold I4Heis ω (ℝ × E2 × ℝ))

/-- Global smooth coordinate diffeomorphism `HeisenbergSemidirectR B ≃ₘ (ℝ × E2 × ℝ)`. -/
def toProdSmoothDiffeomorph (B : E2 →L[ℝ] E2) :
    HeisenbergSemidirectR B ≃ₘ⟮I4Heis, I4Heis⟯ (ℝ × E2 × ℝ) where
  toEquiv := toProd B
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

instance : One (HeisenbergSemidirectR B) := ⟨mk 0 0 0⟩
instance : Mul (HeisenbergSemidirectR B) :=
  ⟨fun p q ↦ mk (p.t + q.t) (p.v + NormedSpace.exp (p.t • B) q.v)
    (p.z + q.z - (1 / 2 : ℝ) * sympForm2 p.v (NormedSpace.exp (p.t • B) q.v))⟩
instance : Inv (HeisenbergSemidirectR B) :=
  ⟨fun p ↦ mk (-p.t) (-(NormedSpace.exp ((-p.t) • B) p.v)) (-p.z)⟩

theorem one_def : (1 : HeisenbergSemidirectR B) = mk 0 0 0 := by rfl
@[simp, grind =] theorem t_one : (1 : HeisenbergSemidirectR B).t = 0 := by rfl
@[simp, grind =] theorem v_one : (1 : HeisenbergSemidirectR B).v = 0 := by rfl
@[simp, grind =] theorem z_one : (1 : HeisenbergSemidirectR B).z = 0 := by rfl
@[simp, grind =] theorem toProd_one : toProd B (1 : HeisenbergSemidirectR B) = 0 := by rfl
@[simp, grind =] theorem t_mul (p q : HeisenbergSemidirectR B) : (p * q).t = p.t + q.t := by rfl
@[simp, grind =] theorem v_mul (p q : HeisenbergSemidirectR B) :
    (p * q).v = p.v + NormedSpace.exp (p.t • B) q.v := by rfl
@[simp, grind =] theorem z_mul (p q : HeisenbergSemidirectR B) :
    (p * q).z = p.z + q.z - (1 / 2 : ℝ) * sympForm2 p.v (NormedSpace.exp (p.t • B) q.v) := by rfl
@[simp, grind =] theorem t_inv (p : HeisenbergSemidirectR B) : p⁻¹.t = -p.t := by rfl
@[simp, grind =] theorem v_inv (p : HeisenbergSemidirectR B) :
    p⁻¹.v = -(NormedSpace.exp ((-p.t) • B) p.v) := by rfl
@[simp, grind =] theorem z_inv (p : HeisenbergSemidirectR B) : p⁻¹.z = -p.z := by rfl

instance [IsTraceless2 B] : Group (HeisenbergSemidirectR B) where
  mul_assoc p q r := by
    ext
    · simp [add_assoc]
    · simp only [v_mul, t_mul, ← TauCeti.SemidirectProdR.expOp_def,
        TauCeti.SemidirectProdR.expOp_apply_add, map_add, add_assoc]
    · simp only [z_mul, v_mul, t_mul]
      have hexp : NormedSpace.exp ((p.t + q.t) • B) r.v =
          NormedSpace.exp (p.t • B) (NormedSpace.exp (q.t • B) r.v) := by
        simpa only [TauCeti.SemidirectProdR.expOp_def] using
          TauCeti.SemidirectProdR.expOp_apply_add B p.t q.t r.v
      rw [hexp, map_add, sympForm2_add_left, sympForm2_add_right,
        sympForm2_exp_eq B p.t q.v (NormedSpace.exp (q.t • B) r.v)]; ring
  one_mul q := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext
    · simp
    · simp
    · simp; ring

private theorem contDiff_sympForm2 : ContDiff ℝ ω (fun uw : E2 × E2 ↦ sympForm2 uw.1 uw.2) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  exact ((p0.contDiff.comp contDiff_fst).mul (p1.contDiff.comp contDiff_snd)).sub
    ((p1.contDiff.comp contDiff_fst).mul (p0.contDiff.comp contDiff_snd))

private theorem contDiff_mul_model (B : E2 →L[ℝ] E2) :
    ContDiff ℝ ω (fun pq : (ℝ × E2 × ℝ) × (ℝ × E2 × ℝ) ↦
      toProd B ((toProd B).symm pq.1 * (toProd B).symm pq.2)) := by
  let H4 := ℝ × E2 × ℝ
  have hp : ContDiff ℝ ω (fun pq : H4 × H4 ↦ pq.1) := contDiff_fst
  have hq : ContDiff ℝ ω (fun pq : H4 × H4 ↦ pq.2) := contDiff_snd
  have hp_t := contDiff_fst.comp hp; have hq_t := contDiff_fst.comp hq
  have hp_v := contDiff_fst.comp (contDiff_snd.comp hp)
  have hq_v := contDiff_fst.comp (contDiff_snd.comp hq)
  have hp_z := contDiff_snd.comp (contDiff_snd.comp hp)
  have hq_z := contDiff_snd.comp (contDiff_snd.comp hq)
  have hact : ContDiff ℝ ω (fun pq : H4 × H4 ↦ NormedSpace.exp (pq.1.1 • B) pq.2.2.1) := by
    simpa only [TauCeti.SemidirectProdR.expOp_def, Function.comp_def] using
      ((TauCeti.SemidirectProdR.contDiff_expOp B).comp hp_t).clm_apply hq_v
  have hz := (hp_z.add hq_z).sub
    ((contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_sympForm2.comp (hp_v.prodMk hact)))
  exact (hp_t.add hq_t).prodMk ((hp_v.add hact).prodMk hz)

private theorem contDiff_inv_model (B : E2 →L[ℝ] E2) :
    ContDiff ℝ ω (fun p : ℝ × E2 × ℝ ↦ toProd B ((toProd B).symm p)⁻¹) := by
  have hp_t : ContDiff ℝ ω (fun p : ℝ × E2 × ℝ ↦ p.1) := contDiff_fst
  have hp_v : ContDiff ℝ ω (fun p : ℝ × E2 × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hp_z : ContDiff ℝ ω (fun p : ℝ × E2 × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hact : ContDiff ℝ ω (fun p : ℝ × E2 × ℝ ↦ -(NormedSpace.exp ((-p.1) • B) p.2.1)) := by
    simpa only [TauCeti.SemidirectProdR.expOp_def, Function.comp_def] using
      (((TauCeti.SemidirectProdR.contDiff_expOp B).comp hp_t.neg).clm_apply hp_v).neg
  exact hp_t.neg.prodMk (hact.prodMk hp_z.neg)

instance [IsTraceless2 B] : LieGroup I4Heis ω (HeisenbergSemidirectR B) where
  contMDiff_mul := by
    change ContMDiff (ModelWithCorners.prod I4Heis I4Heis) I4Heis ω
      (fun pq : (ℝ × E2 × ℝ) × (ℝ × E2 × ℝ) ↦
        toProd B ((toProd B).symm pq.1 * (toProd B).symm pq.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul_model B).contMDiff
  contMDiff_inv := (contDiff_inv_model B).contMDiff

/-- Linear functional `u ↦ sympForm2 v u` on `E2` as a continuous linear map. -/
def sympForm2RightCLM (v : E2) : E2 →L[ℝ] ℝ :=
  v 0 • EuclideanSpace.proj (𝕜 := ℝ) 1 - v 1 • EuclideanSpace.proj (𝕜 := ℝ) 0

@[simp, grind =] theorem sympForm2RightCLM_apply (v u : E2) :
    sympForm2RightCLM v u = sympForm2 v u := by simp [sympForm2RightCLM, sympForm2]

/-- Linear part of left multiplication by `p` on `HeisenbergSemidirectR B`. -/
def mulLeftLinearPart (B : E2 →L[ℝ] E2) (p : HeisenbergSemidirectR B) :
    (ℝ × E2 × ℝ) →L[ℝ] (ℝ × E2 × ℝ) :=
  let projT := ContinuousLinearMap.fst ℝ ℝ (E2 × ℝ)
  let projV := (ContinuousLinearMap.fst ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))
  let projZ := (ContinuousLinearMap.snd ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))
  let actV := (TauCeti.SemidirectProdR.expOp B p.t).comp projV
  projT.prod (actV.prod (projZ - ((1 / 2 : ℝ) • sympForm2RightCLM p.v).comp actV))

@[simp, grind =] theorem mulLeftLinearPart_apply (B : E2 →L[ℝ] E2) (p : HeisenbergSemidirectR B)
    (x : ℝ × E2 × ℝ) :
    mulLeftLinearPart B p x =
      (x.1, NormedSpace.exp (p.t • B) x.2.1,
        x.2.2 - (1 / 2 : ℝ) * sympForm2 p.v (NormedSpace.exp (p.t • B) x.2.1)) := by
  simp [mulLeftLinearPart, TauCeti.SemidirectProdR.expOp_def]

private theorem mul_left_eq_affine (p : HeisenbergSemidirectR B) :
    (p * ·) = (toProd B).symm ∘ (fun x ↦ mulLeftLinearPart B p x + toProd B p) ∘ toProd B := by
  funext q; apply (toProd B).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply, mulLeftLinearPart_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change p.t + q.t = _; simp only [t_def, Prod.fst_add]; exact add_comm _ _
  · change p.v + _ = _; simp only [t_def, v_def, Prod.snd_add, Prod.fst_add]; exact add_comm _ _
  · change p.z + q.z - _ = _; simp only [t_def, v_def, z_def, Prod.snd_add]; ring

/-- Left multiplication `(p * ·)` has manifold derivative `mulLeftLinearPart B p` at every `q`. -/
theorem hasMFDerivAt_mul_left (p q : HeisenbergSemidirectR B) :
    HasMFDerivAt I4Heis I4Heis (p * ·) q (mulLeftLinearPart B p) := by
  rw [mul_left_eq_affine]
  exact ((mulLeftLinearPart B p).hasFDerivAt.add_const (toProd B p)).hasMFDerivAt

/-- Explicit differential of left multiplication by `p` at `q` in model coordinates `ℝ × E2 × ℝ`. -/
theorem mfderiv_mul_left_apply (p q : HeisenbergSemidirectR B) (w : TangentSpace I4Heis q) :
    tangentSpaceCastModel I4Heis (p * q) (mfderiv I4Heis I4Heis (p * ·) q w) =
      mulLeftLinearPart B p (tangentSpaceCastModel I4Heis q w) :=
  congrArg (fun L : TangentSpace I4Heis q →L[ℝ] TangentSpace I4Heis (p * q) ↦
    tangentSpaceCastModel I4Heis (p * q) (L w)) (hasMFDerivAt_mul_left p q).mfderiv

/-- Continuous linear equivalence `(ℝ × E2 × ℝ) ≃L[ℝ] GroupLieAlgebra I4Heis`. -/
def ofProd (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    (ℝ × E2 × ℝ) ≃L[ℝ] GroupLieAlgebra I4Heis (HeisenbergSemidirectR B) :=
  (tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B)).symm

theorem ofProd_def (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    ofProd B = (tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B)).symm := by rfl
@[simp, grind =] theorem tangentSpaceCastModel_ofProd [IsTraceless2 B] (x : ℝ × E2 × ℝ) :
    tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B) (ofProd B x) = x := by rfl
@[simp] theorem ofProd_symm_eq (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    (ofProd B).symm = tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B) := by rfl

/-- Evaluation of the left-invariant vector field generated by `w` at `p` in model coordinates. -/
theorem tangentSpaceCastModel_mulInvariantVectorField [IsTraceless2 B]
    (w : GroupLieAlgebra I4Heis (HeisenbergSemidirectR B)) (p : HeisenbergSemidirectR B) :
    tangentSpaceCastModel I4Heis p (mulInvariantVectorField w p) =
      mulLeftLinearPart B p (tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B) w) :=
  mfderiv_mul_left_apply p 1 w

private def mivDerivAtZero (B : E2 →L[ℝ] E2) (w₀ : ℝ × E2 × ℝ) :
    (ℝ × E2 × ℝ) →L[ℝ] (ℝ × E2 × ℝ) :=
  let projT := ContinuousLinearMap.fst ℝ ℝ (E2 × ℝ)
  let projV := (ContinuousLinearMap.fst ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))
  let dV := (ContinuousLinearMap.toSpanSingleton ℝ (B w₀.2.1)).comp projT
  let sympLeft := w₀.2.1 1 • EuclideanSpace.proj (𝕜 := ℝ) 0 -
    w₀.2.1 0 • EuclideanSpace.proj (𝕜 := ℝ) 1
  (0 : (ℝ × E2 × ℝ) →L[ℝ] ℝ).prod (dV.prod (-((1 / 2 : ℝ) • sympLeft.comp projV)))

private theorem mivDerivAtZero_apply (B : E2 →L[ℝ] E2) (w₀ dx : ℝ × E2 × ℝ) :
    mivDerivAtZero B w₀ dx = (0, dx.1 • B w₀.2.1, -(1 / 2 : ℝ) * sympForm2 dx.2.1 w₀.2.1) := by
  refine Prod.ext rfl (Prod.ext rfl ?_); simp [mivDerivAtZero, sympForm2_apply]; ring

private theorem hasFDerivAt_mulInvariantVectorField_zero [IsTraceless2 B]
    (w : GroupLieAlgebra I4Heis (HeisenbergSemidirectR B)) :
    HasFDerivAt
      (fun p : ℝ × E2 × ℝ ↦ tangentSpaceCastModel I4Heis ((toProd B).symm p)
        (mulInvariantVectorField w ((toProd B).symm p)))
      (mivDerivAtZero B (tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B) w)) 0 := by
  set w₀ : ℝ × E2 × ℝ := tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B) w
  have hfun : (fun p : ℝ × E2 × ℝ ↦ tangentSpaceCastModel I4Heis ((toProd B).symm p)
        (mulInvariantVectorField w ((toProd B).symm p))) =
      fun p : ℝ × E2 × ℝ ↦ (w₀.1, TauCeti.SemidirectProdR.expOp B p.1 w₀.2.1,
        w₀.2.2 - (1 / 2 : ℝ) * sympForm2 p.2.1 (TauCeti.SemidirectProdR.expOp B p.1 w₀.2.1)) := by
    funext p; rw [tangentSpaceCastModel_mulInvariantVectorField, mulLeftLinearPart_apply,
      ← TauCeti.SemidirectProdR.expOp_def, t_toProd_symm, v_toProd_symm]
  rw [hfun]
  let projT := ContinuousLinearMap.fst ℝ ℝ (E2 × ℝ)
  let projV := (ContinuousLinearMap.fst ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))
  have hexp0 : HasDerivAt (fun s : ℝ ↦ TauCeti.SemidirectProdR.expOp B s w₀.2.1) (B w₀.2.1) 0 := by
    have h0 := TauCeti.SemidirectProdR.hasDerivAt_expOp_apply B w₀.2.1 0
    rwa [TauCeti.SemidirectProdR.expOp_zero, one_apply_eq_self] at h0
  have hV : HasFDerivAt (fun p : ℝ × E2 × ℝ ↦ TauCeti.SemidirectProdR.expOp B p.1 w₀.2.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (B w₀.2.1)).comp projT) 0 := by
    have h := hexp0.hasFDerivAt
    rw [← show projT (0 : ℝ × E2 × ℝ) = 0 from rfl] at h
    exact h.comp (0 : ℝ × E2 × ℝ) projT.hasFDerivAt
  have hVi (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 hV
  have hpi (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 projV.hasFDerivAt
  have hsymp := ((hpi 0).fun_mul (hVi 1)).fun_sub ((hpi 1).fun_mul (hVi 0))
  have hZ := (hasFDerivAt_const (𝕜 := ℝ) w₀.2.2 (0 : ℝ × E2 × ℝ)).fun_sub
    (hsymp.const_mul (1 / 2 : ℝ))
  refine ((hasFDerivAt_const (𝕜 := ℝ) w₀.1 (0 : ℝ × E2 × ℝ)).prodMk (hV.prodMk hZ)).congr_fderiv
    (ContinuousLinearMap.ext fun dx ↦ Prod.ext rfl (Prod.ext rfl ?_))
  simp [mivDerivAtZero_apply, projT, projV, sympForm2_apply]; ring

/-- Exact Lie bracket formula on `GroupLieAlgebra I4Heis (HeisenbergSemidirectR B)`. -/
theorem bracket_ofProd [IsTraceless2 B] (τ₁ : ℝ) (u₁ : E2) (ζ₁ : ℝ) (τ₂ : ℝ) (u₂ : E2) (ζ₂ : ℝ) :
    ⁅ofProd B (τ₁, u₁, ζ₁), ofProd B (τ₂, u₂, ζ₂)⁆ =
      ofProd B (0, τ₁ • B u₂ - τ₂ • B u₁, -sympForm2 u₁ u₂) := by
  let f := (toProdSmoothDiffeomorph B).symm
  let v₁ : GroupLieAlgebra I4Heis (HeisenbergSemidirectR B) := ofProd B (τ₁, u₁, ζ₁)
  let v₂ : GroupLieAlgebra I4Heis (HeisenbergSemidirectR B) := ofProd B (τ₂, u₂, ζ₂)
  apply (tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B)).injective
  rw [tangentSpaceCastModel_ofProd]
  let V₁ : (ℝ × E2 × ℝ) → (ℝ × E2 × ℝ) := fun p ↦
    tangentSpaceCastModel I4Heis ((toProd B).symm p)
      (mulInvariantVectorField v₁ ((toProd B).symm p))
  let V₂ : (ℝ × E2 × ℝ) → (ℝ × E2 × ℝ) := fun p ↦
    tangentSpaceCastModel I4Heis ((toProd B).symm p)
      (mulInvariantVectorField v₂ ((toProd B).symm p))
  have hbr : tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B) ⁅v₁, v₂⁆ =
      VectorField.lieBracket ℝ V₁ V₂ 0 := by
    have hpull := VectorField.mpullback_mlieBracket (I := I4Heis) (I' := I4Heis) (n := ∞) (f := f)
      (V := mulInvariantVectorField v₁) (W := mulInvariantVectorField v₂)
      (x₀ := (0 : ℝ × E2 × ℝ)) (mdifferentiableAt_mulInvariantVectorField v₁)
      (mdifferentiableAt_mulInvariantVectorField v₂) f.contMDiff.contMDiffAt (by simp)
    have hmf_inv (x : ℝ × E2 × ℝ) (u : TangentSpace I4Heis (f x)) :
        (mfderiv I4Heis I4Heis f x).inverse u = tangentSpaceCastModel I4Heis (f x) u := by
      have hl : (mfderiv I4Heis I4Heis (toProdSmoothDiffeomorph B) (f x)).comp
          (mfderiv I4Heis I4Heis f x) = ContinuousLinearMap.id ℝ _ := by
        ext u'; exact f.mfderiv_symm_apply_mfderiv_apply (by simp) x u'
      have hr : (mfderiv I4Heis I4Heis f x).comp
          (mfderiv I4Heis I4Heis (toProdSmoothDiffeomorph B) (f x)) =
          ContinuousLinearMap.id ℝ _ := by
        ext u'; exact f.mfderiv_apply_mfderiv_symm_apply (by simp) x u'
      rw [ContinuousLinearMap.inverse_eq hr hl]
      exact congrArg (fun L ↦ L u) (ContinuousLinearMap.id ℝ (ℝ × E2 × ℝ)).mfderiv_eq
    rw [show VectorField.mpullback I4Heis I4Heis f (VectorField.mlieBracket I4Heis
        (mulInvariantVectorField v₁) (mulInvariantVectorField v₂)) 0 =
        tangentSpaceCastModel I4Heis (1 : HeisenbergSemidirectR B) ⁅v₁, v₂⁆ from hmf_inv 0 _,
      show VectorField.mpullback I4Heis I4Heis f (mulInvariantVectorField v₁) = V₁ from
        funext fun x ↦ hmf_inv x _,
      show VectorField.mpullback I4Heis I4Heis f (mulInvariantVectorField v₂) = V₂ from
        funext fun x ↦ hmf_inv x _] at hpull
    let V₁' : Π x : ℝ × E2 × ℝ, TangentSpace I4Heis x := V₁
    let V₂' : Π x : ℝ × E2 × ℝ, TangentSpace I4Heis x := V₂
    have h := VectorField.mlieBracketWithin_eq_lieBracketWithin
      (𝕜 := ℝ) (E := ℝ × E2 × ℝ) (s := Set.univ) (V := V₁') (W := V₂')
    rw [VectorField.mlieBracketWithin_univ, VectorField.lieBracketWithin_univ] at h
    exact hpull.trans (congrFun h 0)
  rw [hbr, VectorField.lieBracket, (hasFDerivAt_mulInvariantVectorField_zero v₁).fderiv,
    (hasFDerivAt_mulInvariantVectorField_zero v₂).fderiv]
  have hV₁0 : V₁ 0 = (τ₁, u₁, ζ₁) := by
    change tangentSpaceCastModel I4Heis 1 (mulInvariantVectorField v₁ 1) = _
    rw [mulInvariantVectorField_one]; rfl
  have hV₂0 : V₂ 0 = (τ₂, u₂, ζ₂) := by
    change tangentSpaceCastModel I4Heis 1 (mulInvariantVectorField v₂ 1) = _
    rw [mulInvariantVectorField_one]; rfl
  rw [hV₁0, hV₂0]
  simp only [v₁, v₂, tangentSpaceCastModel_ofProd, mivDerivAtZero_apply, Prod.mk_sub_mk, sub_zero]
  refine Prod.ext rfl (Prod.ext rfl ?_); rw [sympForm2_swap u₂ u₁]; ring

end HeisenbergSemidirectR

/-! ### Canonical Basis, Unimodularity, and Classes A7 (`U3I0`) and A8 (`U3I2`) -/

private def heisFin4LinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (ℝ × E2 × ℝ) where
  toFun f := (f 0, f 1 • e2Basis0 + f 2 • e2Basis1, f 3)
  map_add' f g := Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;>
    simp [e2Basis0, e2Basis1, EuclideanSpace.single]) rfl)
  map_smul' c f := Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;>
    simp [e2Basis0, e2Basis1, EuclideanSpace.single]) rfl)
  invFun x := ![x.1, x.2.1 0, x.2.1 1, x.2.2]
  left_inv f := by ext i; fin_cases i <;> simp [e2Basis0, e2Basis1, EuclideanSpace.single]
  right_inv x := Prod.ext rfl (Prod.ext (by simpa using (e2_eq_linear_comb x.2.1).symm) rfl)

/-- Canonical 4-element basis `(X₀, X₁, X₂, X₃)` of
`GroupLieAlgebra I4Heis (HeisenbergSemidirectR B)`. -/
def heisBasis4 (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis (HeisenbergSemidirectR B)) :=
  (Pi.basisFun ℝ (Fin 4)).map
    (heisFin4LinearEquiv.trans (HeisenbergSemidirectR.ofProd B).toLinearEquiv)

@[simp] theorem heisBasis4_zero (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    heisBasis4 B 0 = HeisenbergSemidirectR.ofProd B (1, 0, 0) := by
  simp [heisBasis4, heisFin4LinearEquiv]
@[simp] theorem heisBasis4_one (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    heisBasis4 B 1 = HeisenbergSemidirectR.ofProd B (0, EuclideanSpace.single 0 1, 0) := by
  simp [heisBasis4, heisFin4LinearEquiv, e2Basis0]
@[simp] theorem heisBasis4_two (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    heisBasis4 B 2 = HeisenbergSemidirectR.ofProd B (0, EuclideanSpace.single 1 1, 0) := by
  simp [heisBasis4, heisFin4LinearEquiv, e2Basis1]
@[simp] theorem heisBasis4_three (B : E2 →L[ℝ] E2) [IsTraceless2 B] :
    heisBasis4 B 3 = HeisenbergSemidirectR.ofProd B (0, 0, 1) := by
  simp [heisBasis4, heisFin4LinearEquiv]
@[simp] theorem heisBasis4_repr_ofProd (B : E2 →L[ℝ] E2) [IsTraceless2 B]
    (τ : ℝ) (u : E2) (ζ : ℝ) (i : Fin 4) :
    (heisBasis4 B).repr (HeisenbergSemidirectR.ofProd B (τ, u, ζ)) i = ![τ, u 0, u 1, ζ] i := by
  fin_cases i <;> simp [heisBasis4, heisFin4LinearEquiv]

/-- Every traceless Heisenberg semidirect extension has unimodular tangent Lie algebra. -/
instance instIsUnimodularHeisenbergSemidirectR (B : E2 →L[ℝ] E2) [hB : IsTraceless2 B] :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4Heis (HeisenbergSemidirectR B)) where
  trace_ad_eq_zero X := by
    let b := heisBasis4 B
    obtain ⟨⟨τ, u, ζ⟩, rfl⟩ : ∃ x : ℝ × E2 × ℝ, HeisenbergSemidirectR.ofProd B x = X :=
      ⟨(HeisenbergSemidirectR.ofProd B).symm X,
        (HeisenbergSemidirectR.ofProd B).apply_symm_apply X⟩
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_four]
    have htr := hB.trace_eq_zero
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply, b,
      HeisenbergSemidirectR.bracket_ofProd]
    linear_combination τ * htr

/-- Hyperbolic unimodular derivation operator `opA7 : E2 →L[ℝ] E2` swapping `e₀` and `e₁`. -/
def opA7 : E2 →L[ℝ] E2 :=
  (LinearMap.mk (AddHom.mk (fun u : E2 ↦ WithLp.toLp 2 ![u 1, u 0])
    (fun _ _ ↦ by ext i; fin_cases i <;> simp))
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap

theorem opA7_apply (u : E2) : opA7 u = WithLp.toLp 2 ![u 1, u 0] := by rfl
@[simp] theorem opA7_single_zero : opA7 (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 :=
  by ext i; fin_cases i <;> simp [opA7_apply, EuclideanSpace.single]
@[simp] theorem opA7_single_one : opA7 (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 :=
  by ext i; fin_cases i <;> simp [opA7_apply, EuclideanSpace.single]
instance : IsTraceless2 opA7 where trace_eq_zero := by simp [opA7_apply, EuclideanSpace.single]

/-- Simply connected 4-dimensional unimodular Lie group `GroupA7` (`U3I0`). -/
abbrev GroupA7 : Type := HeisenbergSemidirectR opA7
/-- Canonical Lie algebra basis `(X₀, X₁, X₂, X₃)` for `GroupA7` (`U3I0`). -/
def basisA7 : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA7) := heisBasis4 opA7
theorem basisA7_def : basisA7 = heisBasis4 opA7 := by rfl

@[simp] theorem bracket_basisA7_zero_one : ⁅basisA7 0, basisA7 1⁆ = basisA7 2 := by
  simp [basisA7_def, HeisenbergSemidirectR.bracket_ofProd]
@[simp] theorem bracket_basisA7_one_zero : ⁅basisA7 1, basisA7 0⁆ = -basisA7 2 := by
  rw [← lie_skew, bracket_basisA7_zero_one]
@[simp] theorem bracket_basisA7_zero_two : ⁅basisA7 0, basisA7 2⁆ = basisA7 1 := by
  simp [basisA7_def, HeisenbergSemidirectR.bracket_ofProd]
@[simp] theorem bracket_basisA7_two_zero : ⁅basisA7 2, basisA7 0⁆ = -basisA7 1 := by
  rw [← lie_skew, bracket_basisA7_zero_two]
@[simp] theorem bracket_basisA7_one_two : ⁅basisA7 1, basisA7 2⁆ = -basisA7 3 := by
  rw [basisA7_def, heisBasis4_one, heisBasis4_two, heisBasis4_three,
    HeisenbergSemidirectR.bracket_ofProd, ← map_neg]
  congr 1; simp [sympForm2_apply, EuclideanSpace.single]
@[simp] theorem bracket_basisA7_two_one : ⁅basisA7 2, basisA7 1⁆ = basisA7 3 := by
  rw [← lie_skew, bracket_basisA7_one_two, neg_neg]
@[simp] theorem bracket_basisA7_three_right (i : Fin 4) : ⁅basisA7 i, basisA7 3⁆ = 0 := by
  fin_cases i <;> simp [basisA7_def, HeisenbergSemidirectR.bracket_ofProd]
@[simp] theorem bracket_basisA7_three_left (i : Fin 4) : ⁅basisA7 3, basisA7 i⁆ = 0 := by
  rw [← lie_skew, bracket_basisA7_three_right, neg_zero]

/-- Structure constants `c_{ij}^k` of `GroupA7` in `basisA7`. -/
def a7StructConst : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 2 => 1 | 1, 0, 2 => -1 | 0, 2, 1 => 1 | 2, 0, 1 => -1
  | 1, 2, 3 => -1 | 2, 1, 3 => 1 | _, _, _ => 0

/-- Expansion of every Lie bracket `⁅basisA7 i, basisA7 j⁆` in terms of `a7StructConst`. -/
theorem bracket_basisA7_eq_sum (i j : Fin 4) :
    ⁅basisA7 i, basisA7 j⁆ = ∑ k : Fin 4, a7StructConst i j k • basisA7 k := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, a7StructConst]

/-- Elliptic unimodular derivation operator `opA8 : E2 →L[ℝ] E2` (`e₀ ↦ e₁`, `e₁ ↦ -e₀`). -/
def opA8 : E2 →L[ℝ] E2 :=
  (LinearMap.mk (AddHom.mk (fun u : E2 ↦ WithLp.toLp 2 ![-u 1, u 0])
    (fun _ _ ↦ by ext i; fin_cases i <;> simp; ring))
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap

theorem opA8_apply (u : E2) : opA8 u = WithLp.toLp 2 ![-u 1, u 0] := by rfl
@[simp] theorem opA8_single_zero : opA8 (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 :=
  by ext i; fin_cases i <;> simp [opA8_apply, EuclideanSpace.single]
@[simp] theorem opA8_single_one : opA8 (EuclideanSpace.single 1 1) = -EuclideanSpace.single 0 1 :=
  by ext i; fin_cases i <;> simp [opA8_apply, EuclideanSpace.single]
instance : IsTraceless2 opA8 where trace_eq_zero := by simp [opA8_apply, EuclideanSpace.single]

/-- Simply connected 4-dimensional unimodular oscillator Lie group `GroupA8` (`U3I2`). -/
abbrev GroupA8 : Type := HeisenbergSemidirectR opA8
/-- Canonical Lie algebra basis `(X₀, X₁, X₂, X₃)` for `GroupA8` (`U3I2`). -/
def basisA8 : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA8) := heisBasis4 opA8
theorem basisA8_def : basisA8 = heisBasis4 opA8 := by rfl

@[simp] theorem bracket_basisA8_zero_one : ⁅basisA8 0, basisA8 1⁆ = basisA8 2 := by
  simp [basisA8_def, HeisenbergSemidirectR.bracket_ofProd]
@[simp] theorem bracket_basisA8_one_zero : ⁅basisA8 1, basisA8 0⁆ = -basisA8 2 := by
  rw [← lie_skew, bracket_basisA8_zero_one]
@[simp] theorem bracket_basisA8_zero_two : ⁅basisA8 0, basisA8 2⁆ = -basisA8 1 := by
  rw [basisA8_def, heisBasis4_zero, heisBasis4_two, heisBasis4_one,
    HeisenbergSemidirectR.bracket_ofProd, ← map_neg]; congr 1; simp
@[simp] theorem bracket_basisA8_two_zero : ⁅basisA8 2, basisA8 0⁆ = basisA8 1 := by
  rw [← lie_skew, bracket_basisA8_zero_two, neg_neg]
@[simp] theorem bracket_basisA8_one_two : ⁅basisA8 1, basisA8 2⁆ = -basisA8 3 := by
  rw [basisA8_def, heisBasis4_one, heisBasis4_two, heisBasis4_three,
    HeisenbergSemidirectR.bracket_ofProd, ← map_neg]
  congr 1; simp [sympForm2_apply, EuclideanSpace.single]
@[simp] theorem bracket_basisA8_two_one : ⁅basisA8 2, basisA8 1⁆ = basisA8 3 := by
  rw [← lie_skew, bracket_basisA8_one_two, neg_neg]
@[simp] theorem bracket_basisA8_three_right (i : Fin 4) : ⁅basisA8 i, basisA8 3⁆ = 0 := by
  fin_cases i <;> simp [basisA8_def, HeisenbergSemidirectR.bracket_ofProd]
@[simp] theorem bracket_basisA8_three_left (i : Fin 4) : ⁅basisA8 3, basisA8 i⁆ = 0 := by
  rw [← lie_skew, bracket_basisA8_three_right, neg_zero]

/-- Structure constants `c_{ij}^k` of `GroupA8` in `basisA8`. -/
def a8StructConst : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 2 => 1 | 1, 0, 2 => -1 | 0, 2, 1 => -1 | 2, 0, 1 => 1
  | 1, 2, 3 => -1 | 2, 1, 3 => 1 | _, _, _ => 0

/-- Expansion of every Lie bracket `⁅basisA8 i, basisA8 j⁆` in terms of `a8StructConst`. -/
theorem bracket_basisA8_eq_sum (i j : Fin 4) :
    ⁅basisA8 i, basisA8 j⁆ = ∑ k : Fin 4, a8StructConst i j k • basisA8 k := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, a8StructConst]

/-! ### 2. Universal Cover `SL2Cover` (`SL₂(ℝ)~ ≅ SU(1,1)~`) and Class A9 (`U3S1`) -/

/-- Radial factor `√(1 + x² + y²)` in the global Bargmann polar chart of `SL2Cover`. -/
def sl2Rho (x y : ℝ) : ℝ := Real.sqrt (1 + x ^ 2 + y ^ 2)

theorem sl2Rho_def (x y : ℝ) : sl2Rho x y = Real.sqrt (1 + x ^ 2 + y ^ 2) := by rfl
theorem one_le_one_add_sq_add_sq (x y : ℝ) : 1 ≤ 1 + x ^ 2 + y ^ 2 := by nlinarith
theorem one_add_sq_add_sq_pos (x y : ℝ) : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
theorem sl2Rho_pos (x y : ℝ) : 0 < sl2Rho x y := Real.sqrt_pos.mpr (one_add_sq_add_sq_pos x y)
theorem sl2Rho_ne_zero (x y : ℝ) : sl2Rho x y ≠ 0 := (sl2Rho_pos x y).ne'
@[simp] theorem sl2Rho_sq (x y : ℝ) : sl2Rho x y ^ 2 = 1 + x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (one_add_sq_add_sq_pos x y).le
@[simp] theorem sl2Rho_zero_zero : sl2Rho 0 0 = 1 := by simp [sl2Rho]
@[simp] theorem sl2Rho_neg (x y : ℝ) : sl2Rho (-x) (-y) = sl2Rho x y := by simp [sl2Rho]

theorem contDiff_sl2Rho {n : ℕ∞ω} : ContDiff ℝ n (fun xy : ℝ × ℝ ↦ sl2Rho xy.1 xy.2) :=
  ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)).sqrt
    fun xy ↦ (one_add_sq_add_sq_pos xy.1 xy.2).ne'

/-- Global simply connected 3-dimensional Lie group `SL2Cover` on `(ℝ × ℝ) × ℝ`. -/
def SL2Cover : Type := (ℝ × ℝ) × ℝ

namespace SL2Cover

/-- Global coordinate equivalence `SL2Cover ≃ (ℝ × ℝ) × ℝ`. -/
def toProd : SL2Cover ≃ (ℝ × ℝ) × ℝ := Equiv.refl _
/-- Construct a point `(x, y, θ)` of `SL2Cover`. -/
def mk (x y θ : ℝ) : SL2Cover := toProd.symm ((x, y), θ)
/-- First hyperbolic coordinate `x` of `p : SL2Cover`. -/
def x (p : SL2Cover) : ℝ := (toProd p).1.1
/-- Second hyperbolic coordinate `y` of `p : SL2Cover`. -/
def y (p : SL2Cover) : ℝ := (toProd p).1.2
/-- Unwrapped rotation angle `θ ∈ ℝ` of `p : SL2Cover`. -/
def θ (p : SL2Cover) : ℝ := (toProd p).2

@[simp, grind =] theorem x_mk (x₀ y₀ θ₀ : ℝ) : (mk x₀ y₀ θ₀).x = x₀ := by rfl
@[simp, grind =] theorem y_mk (x₀ y₀ θ₀ : ℝ) : (mk x₀ y₀ θ₀).y = y₀ := by rfl
@[simp, grind =] theorem θ_mk (x₀ y₀ θ₀ : ℝ) : (mk x₀ y₀ θ₀).θ = θ₀ := by rfl
@[simp, grind =] theorem toProd_mk (x₀ y₀ θ₀ : ℝ) : toProd (mk x₀ y₀ θ₀) = ((x₀, y₀), θ₀) := by rfl
@[ext] theorem ext {p q : SL2Cover} (hx : p.x = q.x) (hy : p.y = q.y) (hθ : p.θ = q.θ) : p = q :=
  toProd.injective (Prod.ext (Prod.ext hx hy) hθ)
@[simp, grind =] theorem mk_x_y_θ (p : SL2Cover) : mk p.x p.y p.θ = p := ext rfl rfl rfl

instance : TopologicalSpace SL2Cover := inferInstanceAs (TopologicalSpace ((ℝ × ℝ) × ℝ))
instance : T2Space SL2Cover := inferInstanceAs (T2Space ((ℝ × ℝ) × ℝ))
instance : ContractibleSpace SL2Cover := inferInstanceAs (ContractibleSpace ((ℝ × ℝ) × ℝ))
instance : SimplyConnectedSpace SL2Cover := SimplyConnectedSpace.ofContractible SL2Cover
instance : LocallyCompactSpace SL2Cover := inferInstanceAs (LocallyCompactSpace ((ℝ × ℝ) × ℝ))
instance : ChartedSpace ((ℝ × ℝ) × ℝ) SL2Cover :=
  inferInstanceAs (ChartedSpace ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ))
instance : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ω SL2Cover :=
  inferInstanceAs (IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ω ((ℝ × ℝ) × ℝ))

/-- Denominator `r₁ r₂ + a cos(θ₁ + θ₂) + b sin(θ₁ + θ₂)` of the angle-addition law. -/
def mulDenom (p q : SL2Cover) : ℝ :=
  sl2Rho p.x p.y * sl2Rho q.x q.y + (p.x * q.x + p.y * q.y) * Real.cos (p.θ + q.θ) +
    (p.y * q.x - p.x * q.y) * Real.sin (p.θ + q.θ)
/-- Numerator `b cos(θ₁ + θ₂) - a sin(θ₁ + θ₂)` of the angle-addition law. -/
def mulNumer (p q : SL2Cover) : ℝ :=
  (p.y * q.x - p.x * q.y) * Real.cos (p.θ + q.θ) - (p.x * q.x + p.y * q.y) * Real.sin (p.θ + q.θ)

instance : One SL2Cover := ⟨mk 0 0 0⟩
instance : Inv SL2Cover := ⟨fun p ↦ mk (-p.x) (-p.y) (-p.θ)⟩
instance : Mul SL2Cover :=
  ⟨fun p q ↦ mk
    (sl2Rho p.x p.y * (Real.cos p.θ * q.x - Real.sin p.θ * q.y) +
      sl2Rho q.x q.y * (Real.cos q.θ * p.x + Real.sin q.θ * p.y))
    (sl2Rho p.x p.y * (Real.sin p.θ * q.x + Real.cos p.θ * q.y) +
      sl2Rho q.x q.y * (-Real.sin q.θ * p.x + Real.cos q.θ * p.y))
    (p.θ + q.θ + Real.arctan (mulNumer p q / mulDenom p q))⟩

@[simp, grind =] theorem x_one : (1 : SL2Cover).x = 0 := by rfl
@[simp, grind =] theorem y_one : (1 : SL2Cover).y = 0 := by rfl
@[simp, grind =] theorem θ_one : (1 : SL2Cover).θ = 0 := by rfl
@[simp, grind =] theorem x_inv (p : SL2Cover) : p⁻¹.x = -p.x := by rfl
@[simp, grind =] theorem y_inv (p : SL2Cover) : p⁻¹.y = -p.y := by rfl
@[simp, grind =] theorem θ_inv (p : SL2Cover) : p⁻¹.θ = -p.θ := by rfl
@[simp, grind =] theorem x_mul (p q : SL2Cover) :
    (p * q).x = sl2Rho p.x p.y * (Real.cos p.θ * q.x - Real.sin p.θ * q.y) +
      sl2Rho q.x q.y * (Real.cos q.θ * p.x + Real.sin q.θ * p.y) := by rfl
@[simp, grind =] theorem y_mul (p q : SL2Cover) :
    (p * q).y = sl2Rho p.x p.y * (Real.sin p.θ * q.x + Real.cos p.θ * q.y) +
      sl2Rho q.x q.y * (-Real.sin q.θ * p.x + Real.cos q.θ * p.y) := by rfl
@[simp, grind =] theorem θ_mul (p q : SL2Cover) :
    (p * q).θ = p.θ + q.θ + Real.arctan (mulNumer p q / mulDenom p q) := by rfl

/-- Key determinant identity ensuring strict positivity of `mulDenom p q` everywhere. -/
theorem sq_rho_mul_sub_sq_aux (p q : SL2Cover) :
    let a := p.x * q.x + p.y * q.y; let b := p.y * q.x - p.x * q.y
    let c := Real.cos (p.θ + q.θ); let s := Real.sin (p.θ + q.θ)
    (sl2Rho p.x p.y * sl2Rho q.x q.y) ^ 2 - (a * c + b * s) ^ 2 =
      1 + p.x ^ 2 + p.y ^ 2 + q.x ^ 2 + q.y ^ 2 + (b * c - a * s) ^ 2 := by
  dsimp only
  have h1 := sl2Rho_sq p.x p.y; have h2 := sl2Rho_sq q.x q.y
  have h3 := Real.cos_sq_add_sin_sq (p.θ + q.θ)
  have hpoly : (sl2Rho p.x p.y * sl2Rho q.x q.y) ^ 2 -
      ((p.x * q.x + p.y * q.y) * Real.cos (p.θ + q.θ) +
        (p.y * q.x - p.x * q.y) * Real.sin (p.θ + q.θ)) ^ 2 -
      ((p.y * q.x - p.x * q.y) * Real.cos (p.θ + q.θ) -
        (p.x * q.x + p.y * q.y) * Real.sin (p.θ + q.θ)) ^ 2 =
      sl2Rho p.x p.y ^ 2 * sl2Rho q.x q.y ^ 2 -
        ((p.x * q.x + p.y * q.y) ^ 2 + (p.y * q.x - p.x * q.y) ^ 2) *
          (Real.cos (p.θ + q.θ) ^ 2 + Real.sin (p.θ + q.θ) ^ 2) := by ring
  rw [h1, h2, h3] at hpoly; linarith

theorem mulDenom_pos (p q : SL2Cover) : 0 < mulDenom p q := by
  have hr : 0 < sl2Rho p.x p.y * sl2Rho q.x q.y :=
    mul_pos (sl2Rho_pos p.x p.y) (sl2Rho_pos q.x q.y)
  have hid := sq_rho_mul_sub_sq_aux p q; dsimp only at hid
  have hnn : 0 ≤ p.x ^ 2 + p.y ^ 2 + q.x ^ 2 + q.y ^ 2 +
      ((p.y * q.x - p.x * q.y) * Real.cos (p.θ + q.θ) -
        (p.x * q.x + p.y * q.y) * Real.sin (p.θ + q.θ)) ^ 2 := by positivity
  simp only [mulDenom, add_assoc]
  by_contra! hle; nlinarith

/-- Norm-square identity relating `mulDenom` and `mulNumer` to `sl2Rho (p * q).x (p * q).y`. -/
theorem mulDenom_sq_add_mulNumer_sq (p q : SL2Cover) :
    mulDenom p q ^ 2 + mulNumer p q ^ 2 = sl2Rho (p * q).x (p * q).y ^ 2 := by
  rw [sl2Rho_sq, x_mul, y_mul]; simp only [mulDenom, mulNumer, Real.cos_add, Real.sin_add]
  have hr₁ := sl2Rho_sq p.x p.y; have hr₂ := sl2Rho_sq q.x q.y
  have hcs₁ := Real.cos_sq_add_sin_sq p.θ; have hcs₂ := Real.cos_sq_add_sin_sq q.θ
  have hdiff : (sl2Rho p.x p.y * sl2Rho q.x q.y +
        (p.x * q.x + p.y * q.y) * (Real.cos p.θ * Real.cos q.θ - Real.sin p.θ * Real.sin q.θ) +
        (p.y * q.x - p.x * q.y) * (Real.sin p.θ * Real.cos q.θ + Real.cos p.θ * Real.sin q.θ)) ^ 2 +
      ((p.y * q.x - p.x * q.y) * (Real.cos p.θ * Real.cos q.θ - Real.sin p.θ * Real.sin q.θ) -
        (p.x * q.x + p.y * q.y) * (Real.sin p.θ * Real.cos q.θ + Real.cos p.θ * Real.sin q.θ)) ^ 2 -
      (1 + (sl2Rho p.x p.y * (Real.cos p.θ * q.x - Real.sin p.θ * q.y) +
          sl2Rho q.x q.y * (Real.cos q.θ * p.x + Real.sin q.θ * p.y)) ^ 2 +
        (sl2Rho p.x p.y * (Real.sin p.θ * q.x + Real.cos p.θ * q.y) +
          sl2Rho q.x q.y * (-Real.sin q.θ * p.x + Real.cos q.θ * p.y)) ^ 2) =
      sl2Rho p.x p.y ^ 2 * sl2Rho q.x q.y ^ 2 +
        (p.x ^ 2 + p.y ^ 2) * (q.x ^ 2 + q.y ^ 2) *
          (Real.cos p.θ ^ 2 + Real.sin p.θ ^ 2) * (Real.cos q.θ ^ 2 + Real.sin q.θ ^ 2) -
        (1 + sl2Rho p.x p.y ^ 2 * (q.x ^ 2 + q.y ^ 2) * (Real.cos p.θ ^ 2 + Real.sin p.θ ^ 2) +
          sl2Rho q.x q.y ^ 2 * (p.x ^ 2 + p.y ^ 2) * (Real.cos q.θ ^ 2 + Real.sin q.θ ^ 2)) := by
    ring
  rw [hcs₁, hcs₂, hr₁, hr₂] at hdiff; linarith

private theorem sqrt_mul_cos_arctan_div {U V : ℝ} (hU : 0 < U) :
    Real.sqrt (U ^ 2 + V ^ 2) * Real.cos (Real.arctan (V / U)) = U := by
  rw [Real.cos_arctan, show 1 + (V / U) ^ 2 = (U ^ 2 + V ^ 2) / U ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hU.le]
  have : Real.sqrt (U ^ 2 + V ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private theorem sqrt_mul_sin_arctan_div {U V : ℝ} (hU : 0 < U) :
    Real.sqrt (U ^ 2 + V ^ 2) * Real.sin (Real.arctan (V / U)) = V := by
  rw [Real.sin_arctan, show 1 + (V / U) ^ 2 = (U ^ 2 + V ^ 2) / U ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hU.le]
  have : Real.sqrt (U ^ 2 + V ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

theorem sl2Rho_mul_cos_θ_mul (p q : SL2Cover) :
    sl2Rho (p * q).x (p * q).y * Real.cos (p * q).θ =
      sl2Rho p.x p.y * Real.cos p.θ * (sl2Rho q.x q.y * Real.cos q.θ) -
        sl2Rho p.x p.y * Real.sin p.θ * (sl2Rho q.x q.y * Real.sin q.θ) +
        (p.x * q.x + p.y * q.y) := by
  rw [θ_mul, Real.cos_add, show sl2Rho (p * q).x (p * q).y =
    Real.sqrt (mulDenom p q ^ 2 + mulNumer p q ^ 2) by
      rw [mulDenom_sq_add_mulNumer_sq, Real.sqrt_sq (sl2Rho_pos _ _).le]]
  have hc := sqrt_mul_cos_arctan_div (V := mulNumer p q) (mulDenom_pos p q)
  have hs := sqrt_mul_sin_arctan_div (V := mulNumer p q) (mulDenom_pos p q)
  have h1 : Real.sqrt (mulDenom p q ^ 2 + mulNumer p q ^ 2) *
      (Real.cos (p.θ + q.θ) * Real.cos (Real.arctan (mulNumer p q / mulDenom p q)) -
        Real.sin (p.θ + q.θ) * Real.sin (Real.arctan (mulNumer p q / mulDenom p q))) =
      Real.cos (p.θ + q.θ) * mulDenom p q - Real.sin (p.θ + q.θ) * mulNumer p q := by
    linear_combination Real.cos (p.θ + q.θ) * hc - Real.sin (p.θ + q.θ) * hs
  rw [h1]; simp only [mulDenom, mulNumer]
  linear_combination (p.x * q.x + p.y * q.y) * Real.cos_sq_add_sin_sq (p.θ + q.θ) +
    sl2Rho p.x p.y * sl2Rho q.x q.y * Real.cos_add p.θ q.θ

theorem sl2Rho_mul_sin_θ_mul (p q : SL2Cover) :
    sl2Rho (p * q).x (p * q).y * Real.sin (p * q).θ =
      sl2Rho p.x p.y * Real.sin p.θ * (sl2Rho q.x q.y * Real.cos q.θ) +
        sl2Rho p.x p.y * Real.cos p.θ * (sl2Rho q.x q.y * Real.sin q.θ) +
        (p.y * q.x - p.x * q.y) := by
  rw [θ_mul, Real.sin_add, show sl2Rho (p * q).x (p * q).y =
    Real.sqrt (mulDenom p q ^ 2 + mulNumer p q ^ 2) by
      rw [mulDenom_sq_add_mulNumer_sq, Real.sqrt_sq (sl2Rho_pos _ _).le]]
  have hc := sqrt_mul_cos_arctan_div (V := mulNumer p q) (mulDenom_pos p q)
  have hs := sqrt_mul_sin_arctan_div (V := mulNumer p q) (mulDenom_pos p q)
  have h1 : Real.sqrt (mulDenom p q ^ 2 + mulNumer p q ^ 2) *
      (Real.sin (p.θ + q.θ) * Real.cos (Real.arctan (mulNumer p q / mulDenom p q)) +
        Real.cos (p.θ + q.θ) * Real.sin (Real.arctan (mulNumer p q / mulDenom p q))) =
      Real.sin (p.θ + q.θ) * mulDenom p q + Real.cos (p.θ + q.θ) * mulNumer p q := by
    linear_combination Real.sin (p.θ + q.θ) * hc + Real.cos (p.θ + q.θ) * hs
  rw [h1]; simp only [mulDenom, mulNumer]
  linear_combination (p.y * q.x - p.x * q.y) * Real.cos_sq_add_sin_sq (p.θ + q.θ) +
    sl2Rho p.x p.y * sl2Rho q.x q.y * Real.sin_add p.θ q.θ

/-- Covering projection `π : SL2Cover → Matrix (Fin 2) (Fin 2) ℂ` onto `SU(1, 1) ⊂ M₂(ℂ)`. -/
def toSU11Matrix (p : SL2Cover) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := sl2Rho p.x p.y
  !![(↑(r * Real.cos p.θ) + ↑(r * Real.sin p.θ) * Complex.I), (↑p.x + ↑p.y * Complex.I);
     (↑p.x - ↑p.y * Complex.I), (↑(r * Real.cos p.θ) - ↑(r * Real.sin p.θ) * Complex.I)]

/-- The covering projection `toSU11Matrix` preserves multiplication identically. -/
theorem toSU11Matrix_mul (p q : SL2Cover) :
    toSU11Matrix (p * q) = toSU11Matrix p * toSU11Matrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, toSU11Matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    (try rw [sl2Rho_mul_cos_θ_mul]) <;>
    (try rw [sl2Rho_mul_sin_θ_mul]) <;>
    (try rw [x_mul]) <;>
    (try rw [y_mul]) <;>
    ring

theorem contDiff_mul_model {n : ℕ∞ω} :
    ContDiff ℝ n (fun pq : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) ↦
      toProd (toProd.symm pq.1 * toProd.symm pq.2)) := by
  let P6 := ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)
  have p1 : ContDiff ℝ n (fun pq : P6 ↦ pq.1) := contDiff_fst
  have p2 : ContDiff ℝ n (fun pq : P6 ↦ pq.2) := contDiff_snd
  have px := contDiff_fst.comp (contDiff_fst.comp p1)
  have py := contDiff_snd.comp (contDiff_fst.comp p1)
  have pθ := contDiff_snd.comp p1
  have qx := contDiff_fst.comp (contDiff_fst.comp p2)
  have qy := contDiff_snd.comp (contDiff_fst.comp p2)
  have qθ := contDiff_snd.comp p2
  have r₁ := contDiff_sl2Rho.comp (px.prodMk py); have r₂ := contDiff_sl2Rho.comp (qx.prodMk qy)
  have cp := Real.contDiff_cos.comp pθ; have sp := Real.contDiff_sin.comp pθ
  have cq := Real.contDiff_cos.comp qθ; have sq := Real.contDiff_sin.comp qθ
  have x12 := (r₁.mul ((cp.mul qx).sub (sp.mul qy))).add (r₂.mul ((cq.mul px).add (sq.mul py)))
  have y12 := (r₁.mul ((sp.mul qx).add (cp.mul qy))).add
    (r₂.mul (((sq.neg).mul px).add (cq.mul py)))
  have ha := (px.mul qx).add (py.mul qy); have hb := (py.mul qx).sub (px.mul qy)
  have hc := Real.contDiff_cos.comp (pθ.add qθ); have hs := Real.contDiff_sin.comp (pθ.add qθ)
  have hquot : ContDiff ℝ n
      (fun pq : P6 ↦ mulNumer (toProd.symm pq.1) (toProd.symm pq.2) /
        mulDenom (toProd.symm pq.1) (toProd.symm pq.2)) :=
    ((hb.mul hc).sub (ha.mul hs)).div (((r₁.mul r₂).add (ha.mul hc)).add (hb.mul hs))
      fun pq ↦ (mulDenom_pos (toProd.symm pq.1) (toProd.symm pq.2)).ne'
  exact (x12.prodMk y12).prodMk ((pθ.add qθ).add (Real.contDiff_arctan.comp hquot))

theorem contDiff_inv_model {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (ℝ × ℝ) × ℝ ↦ toProd (toProd.symm p)⁻¹) :=
  ((contDiff_fst.comp contDiff_fst).neg.prodMk
    (contDiff_snd.comp contDiff_fst).neg).prodMk contDiff_snd.neg

private theorem one_mul_sl2 (q : SL2Cover) : 1 * q = q := by ext <;> simp [mulNumer]
private theorem mul_one_sl2 (p : SL2Cover) : p * 1 = p := by ext <;> simp [mulNumer]
private theorem inv_mul_cancel_sl2 (p : SL2Cover) : p⁻¹ * p = 1 := by
  ext
  · simp; ring
  · simp; ring
  · have hnum : mulNumer p⁻¹ p = 0 := by simp [mulNumer]; ring
    simp [hnum]

private theorem eq_zero_of_continuous_int_valued {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ t : ℝ, ∃ k : ℤ, g t = k) (h0 : g 0 = 0) : g 1 = 0 := by
  obtain ⟨k₁, hk₁⟩ := hint 1
  rcases lt_trichotomy k₁ 0 with hneg | rfl | hpos
  · have hmem : (-1 / 2 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
      rw [hk₁, h0]; have : (k₁ : ℝ) ≤ -1 := by exact_mod_cast (by omega : k₁ ≤ -1)
      exact ⟨by linarith, by norm_num⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn hmem
    obtain ⟨m, hm⟩ := hint t
    have : (2 * m : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (m : ℝ)) = -1)
    omega
  · simpa using hk₁
  · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
      rw [hk₁, h0]; have : (1 : ℝ) ≤ k₁ := by exact_mod_cast (by omega : 1 ≤ k₁)
      exact ⟨by norm_num, by linarith⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hg.continuousOn hmem
    obtain ⟨m, hm⟩ := hint t
    have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (m : ℝ)) = 1)
    omega

private theorem mul_assoc_sl2 (p q r : SL2Cover) : (p * q) * r = p * (q * r) := by
  have hxy_and_int (a b c : SL2Cover) :
      ((a * b) * c).x = (a * (b * c)).x ∧ ((a * b) * c).y = (a * (b * c)).y ∧
      ∃ k : ℤ, (((a * b) * c).θ - (a * (b * c)).θ) / (2 * Real.pi) = k := by
    set L := (a * b) * c; set R := a * (b * c)
    have hmat : toSU11Matrix L = toSU11Matrix R := by
      simp only [L, R, toSU11Matrix_mul, Matrix.mul_assoc]
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
    simp only [toSU11Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h01
    have hx : L.x = R.x := by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] using congrArg Complex.re h01
    have hy : L.y = R.y := by
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] using
        congrArg Complex.im h01
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
    simp only [toSU11Matrix, Matrix.of_apply, Matrix.cons_val_zero] at h00
    have hre : sl2Rho L.x L.y * Real.cos L.θ = sl2Rho R.x R.y * Real.cos R.θ := by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] using congrArg Complex.re h00
    have him : sl2Rho L.x L.y * Real.sin L.θ = sl2Rho R.x R.y * Real.sin R.θ := by
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] using
        congrArg Complex.im h00
    rw [hx, hy] at hre him
    have hcos := mul_left_cancel₀ (sl2Rho_ne_zero R.x R.y) hre
    have hsin := mul_left_cancel₀ (sl2Rho_ne_zero R.x R.y) him
    have hexp : Complex.exp (↑L.θ * Complex.I) = Complex.exp (↑R.θ * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      exact_mod_cast congrArg₂ (fun u v : ℝ ↦ (u : ℂ) + (v : ℂ) * Complex.I) hcos hsin
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_im := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, show Complex.im (2 * ↑Real.pi * Complex.I) = 2 * Real.pi by simp] at hk_im
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine ⟨hx, hy, k, ?_⟩
    field_simp; linarith
  obtain ⟨hx, hy, -⟩ := hxy_and_int p q r
  refine ext hx hy ?_
  let mulP : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ :=
    fun ab ↦ toProd (toProd.symm ab.1 * toProd.symm ab.2)
  have hcont_mul : Continuous mulP := (contDiff_mul_model (n := ∞)).continuous
  let rayP (a : SL2Cover) (t : ℝ) : (ℝ × ℝ) × ℝ := ((t * a.x, t * a.y), t * a.θ)
  have hcont_ray (a : SL2Cover) : Continuous (rayP a) :=
    ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)).prodMk
      (continuous_id.mul continuous_const)
  let g : ℝ → ℝ := fun t ↦
    ((mulP (mulP (rayP p t, rayP q t), rayP r t)).2 -
      (mulP (rayP p t, mulP (rayP q t, rayP r t))).2) / (2 * Real.pi)
  have hg_cont : Continuous g := by
    have hL := hcont_mul.comp ((hcont_mul.comp ((hcont_ray p).prodMk (hcont_ray q))).prodMk
      (hcont_ray r))
    have hR := hcont_mul.comp ((hcont_ray p).prodMk (hcont_mul.comp
      ((hcont_ray q).prodMk (hcont_ray r))))
    exact ((continuous_snd.comp hL).sub (continuous_snd.comp hR)).div_const (2 * Real.pi)
  have hg0 : g 0 = 0 := by
    have hr0 (a : SL2Cover) : rayP a 0 = toProd 1 := by simp [rayP]; rfl
    have hm1 : mulP (toProd 1, toProd 1) = toProd 1 := by
      change toProd ((1 : SL2Cover) * 1) = toProd 1; rw [one_mul_sl2]
    simp [g, hr0, hm1]
  have hg1 : g 1 = 0 := eq_zero_of_continuous_int_valued hg_cont
    (fun t ↦ (hxy_and_int (toProd.symm (rayP p t)) (toProd.symm (rayP q t))
      (toProd.symm (rayP r t))).2.2) hg0
  have hr1 (a : SL2Cover) : toProd.symm (rayP a 1) = a := by ext <;> (simp [rayP]; rfl)
  change (((toProd.symm (rayP p 1) * toProd.symm (rayP q 1)) * toProd.symm (rayP r 1)).θ -
    (toProd.symm (rayP p 1) * (toProd.symm (rayP q 1) * toProd.symm (rayP r 1))).θ) /
    (2 * Real.pi) = 0 at hg1
  rw [hr1 p, hr1 q, hr1 r, div_eq_zero_iff] at hg1
  exact sub_eq_zero.mp (hg1.resolve_right (by positivity))

instance : Group SL2Cover where
  mul_assoc := by exact mul_assoc_sl2
  one_mul := by exact one_mul_sl2
  mul_one := by exact mul_one_sl2
  inv_mul_cancel := by exact inv_mul_cancel_sl2

instance : LieGroup 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ SL2Cover where
  contMDiff_mul := by
    change ContMDiff (ModelWithCorners.prod 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ))
      𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
      (fun pq : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) ↦ toProd (toProd.symm pq.1 * toProd.symm pq.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul_model (n := ∞)).contMDiff
  contMDiff_inv := (contDiff_inv_model (n := ∞)).contMDiff

end SL2Cover

/-! ### 4-Dimensional Group `GroupA9` (`SL2Cover × ℝ`, `U3S1`) and Lie Algebra Basis -/

/-- Model with corners `𝓘(ℝ, ((ℝ × ℝ) × ℝ) × ℝ)` for `GroupA9`. -/
abbrev I4A9 : ModelWithCorners ℝ (((ℝ × ℝ) × ℝ) × ℝ) (((ℝ × ℝ) × ℝ) × ℝ) :=
  𝓘(ℝ, ((ℝ × ℝ) × ℝ) × ℝ)
/-- Simply connected 4-dimensional unimodular Lie group `GroupA9` (`SL₂(ℝ)~ × ℝ`, `U3S1`). -/
def GroupA9 : Type := ((ℝ × ℝ) × ℝ) × ℝ

namespace GroupA9

/-- Global coordinate equivalence `GroupA9 ≃ ((ℝ × ℝ) × ℝ) × ℝ`. -/
def toProd : GroupA9 ≃ ((ℝ × ℝ) × ℝ) × ℝ := Equiv.refl _
/-- Construct a point `(p, z)` of `GroupA9` from `p : SL2Cover` and `z : ℝ`. -/
def mk (p : SL2Cover) (z : ℝ) : GroupA9 := toProd.symm (SL2Cover.toProd p, z)
/-- Projection `GroupA9 → SL2Cover` onto the `SL₂(ℝ)~` factor. -/
def sl2 (g : GroupA9) : SL2Cover := SL2Cover.toProd.symm (toProd g).1
/-- Projection `GroupA9 → ℝ` onto the central Euclidean factor. -/
def z (g : GroupA9) : ℝ := (toProd g).2

@[simp, grind =] theorem sl2_mk (p : SL2Cover) (z₀ : ℝ) : (mk p z₀).sl2 = p := by rfl
@[simp, grind =] theorem z_mk (p : SL2Cover) (z₀ : ℝ) : (mk p z₀).z = z₀ := by rfl
@[ext] theorem ext {g h : GroupA9} (hsl2 : g.sl2 = h.sl2) (hz : g.z = h.z) : g = h :=
  toProd.injective (Prod.ext (congrArg SL2Cover.toProd hsl2) hz)

instance : TopologicalSpace GroupA9 := inferInstanceAs (TopologicalSpace (((ℝ × ℝ) × ℝ) × ℝ))
instance : T2Space GroupA9 := inferInstanceAs (T2Space (((ℝ × ℝ) × ℝ) × ℝ))
instance : ContractibleSpace GroupA9 := inferInstanceAs (ContractibleSpace (((ℝ × ℝ) × ℝ) × ℝ))
instance : SimplyConnectedSpace GroupA9 := SimplyConnectedSpace.ofContractible GroupA9
instance : LocallyCompactSpace GroupA9 :=
  inferInstanceAs (LocallyCompactSpace (((ℝ × ℝ) × ℝ) × ℝ))
instance : ChartedSpace (((ℝ × ℝ) × ℝ) × ℝ) GroupA9 :=
  inferInstanceAs (ChartedSpace (((ℝ × ℝ) × ℝ) × ℝ) (((ℝ × ℝ) × ℝ) × ℝ))
instance : IsManifold I4A9 ω GroupA9 :=
  inferInstanceAs (IsManifold I4A9 ω (((ℝ × ℝ) × ℝ) × ℝ))

/-- Global smooth coordinate diffeomorphism `GroupA9 ≃ₘ (((ℝ × ℝ) × ℝ) × ℝ)`. -/
def toProdDiffeomorph : GroupA9 ≃ₘ⟮I4A9, I4A9⟯ (((ℝ × ℝ) × ℝ) × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

instance : One GroupA9 := ⟨mk 1 0⟩
instance : Mul GroupA9 := ⟨fun g h ↦ mk (g.sl2 * h.sl2) (g.z + h.z)⟩
instance : Inv GroupA9 := ⟨fun g ↦ mk g.sl2⁻¹ (-g.z)⟩

@[simp, grind =] theorem sl2_one : (1 : GroupA9).sl2 = 1 := by rfl
@[simp, grind =] theorem z_one : (1 : GroupA9).z = 0 := by rfl
@[simp, grind =] theorem toProd_one : toProd (1 : GroupA9) = 0 := by rfl
@[simp, grind =] theorem sl2_mul (g h : GroupA9) : (g * h).sl2 = g.sl2 * h.sl2 := by rfl
@[simp, grind =] theorem z_mul (g h : GroupA9) : (g * h).z = g.z + h.z := by rfl
@[simp, grind =] theorem sl2_inv (g : GroupA9) : g⁻¹.sl2 = g.sl2⁻¹ := by rfl
@[simp, grind =] theorem z_inv (g : GroupA9) : g⁻¹.z = -g.z := by rfl

instance : Group GroupA9 where
  mul_assoc g h k := by ext <;> simp [mul_assoc, add_assoc]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

instance : LieGroup I4A9 ∞ GroupA9 where
  contMDiff_mul := by
    let M4 := ((ℝ × ℝ) × ℝ) × ℝ
    change ContMDiff (ModelWithCorners.prod I4A9 I4A9) I4A9 ∞
      (fun gh : M4 × M4 ↦ toProd (toProd.symm gh.1 * toProd.symm gh.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hg : ContDiff ℝ ∞ (fun gh : M4 × M4 ↦ gh.1) := contDiff_fst
    have hh : ContDiff ℝ ∞ (fun gh : M4 × M4 ↦ gh.2) := contDiff_snd
    have hsl2 := (SL2Cover.contDiff_mul_model (n := ∞)).comp
      ((contDiff_fst.comp hg).prodMk (contDiff_fst.comp hh))
    exact (hsl2.prodMk ((contDiff_snd.comp hg).add (contDiff_snd.comp hh))).contMDiff
  contMDiff_inv := by
    change ContMDiff I4A9 I4A9 ∞ (fun g : ((ℝ × ℝ) × ℝ) × ℝ ↦ toProd (toProd.symm g)⁻¹)
    exact (((SL2Cover.contDiff_inv_model (n := ∞)).comp contDiff_fst).prodMk
      contDiff_snd.neg).contMDiff

/-- Continuous linear equivalence `(((ℝ × ℝ) × ℝ) × ℝ) ≃L[ℝ] GroupLieAlgebra I4A9 GroupA9`. -/
def ofProdEquiv : (((ℝ × ℝ) × ℝ) × ℝ) ≃L[ℝ] GroupLieAlgebra I4A9 GroupA9 :=
  (tangentSpaceCastModel I4A9 (1 : GroupA9)).symm
/-- Curried tangent constructor `ofProd ((vx, vy), vθ) vz` in `GroupLieAlgebra I4A9 GroupA9`. -/
def ofProd (u : (ℝ × ℝ) × ℝ) (ζ : ℝ) : GroupLieAlgebra I4A9 GroupA9 := ofProdEquiv (u, ζ)

theorem ofProd_def (u : (ℝ × ℝ) × ℝ) (ζ : ℝ) : ofProd u ζ = ofProdEquiv (u, ζ) := by rfl
@[simp, grind =] theorem tangentSpaceCastModel_ofProdEquiv (v : ((ℝ × ℝ) × ℝ) × ℝ) :
    tangentSpaceCastModel I4A9 (1 : GroupA9) (ofProdEquiv v) = v := by rfl
@[simp, grind =] theorem tangentSpaceCastModel_ofProd (u : (ℝ × ℝ) × ℝ) (ζ : ℝ) :
    tangentSpaceCastModel I4A9 (1 : GroupA9) (ofProd u ζ) = (u, ζ) := by rfl

private abbrev M4 : Type := ((ℝ × ℝ) × ℝ) × ℝ
private def πx : M4 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ))
private def πy : M4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ))
private def πθ : M4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ)
private def πz : M4 →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) ℝ

private theorem hasFDerivAt_div_of_eq_zero {N D : M4 → ℝ} {N' D' : M4 →L[ℝ] ℝ}
    (hN : HasFDerivAt N N' 0) (hD : HasFDerivAt D D' 0) (hN0 : N 0 = 0) (hD0 : D 0 ≠ 0) :
    HasFDerivAt (fun q ↦ N q / D q) ((D 0)⁻¹ • N') 0 := by
  have hinv := (hasDerivAt_inv hD0).comp_hasFDerivAt 0 hD
  refine ((hN.fun_mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ (div_eq_mul_inv (N q) (D q)).symm)).congr_fderiv ?_
  simp [hN0]

/-- Differential at `1` of left multiplication by `g` on `GroupA9` in model coordinates. -/
def mulLeftDerivAtOne (g : GroupA9) : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
  let p := g.sl2; let r₁ := sl2Rho p.x p.y
  let Lx := (r₁ * Real.cos p.θ) • πx - (r₁ * Real.sin p.θ) • πy + p.y • πθ
  let Ly := (r₁ * Real.sin p.θ) • πx + (r₁ * Real.cos p.θ) • πy - p.x • πθ
  let Lθ := πθ + r₁⁻¹ • ((p.y * Real.cos p.θ - p.x * Real.sin p.θ) • πx -
    (p.x * Real.cos p.θ + p.y * Real.sin p.θ) • πy)
  ((Lx.prod Ly).prod Lθ).prod πz

@[simp, grind =] theorem mulLeftDerivAtOne_apply (g : GroupA9) (v : (((ℝ × ℝ) × ℝ) × ℝ)) :
    mulLeftDerivAtOne g v =
      (((sl2Rho g.sl2.x g.sl2.y *
            (Real.cos g.sl2.θ * v.1.1.1 - Real.sin g.sl2.θ * v.1.1.2) + g.sl2.y * v.1.2,
          sl2Rho g.sl2.x g.sl2.y *
            (Real.sin g.sl2.θ * v.1.1.1 + Real.cos g.sl2.θ * v.1.1.2) - g.sl2.x * v.1.2),
        v.1.2 + ((g.sl2.y * Real.cos g.sl2.θ - g.sl2.x * Real.sin g.sl2.θ) * v.1.1.1 -
          (g.sl2.x * Real.cos g.sl2.θ + g.sl2.y * Real.sin g.sl2.θ) * v.1.1.2) /
          sl2Rho g.sl2.x g.sl2.y), v.2) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl <;>
    simp [mulLeftDerivAtOne, πx, πy, πθ, div_eq_inv_mul] <;> ring

private theorem hasFDerivAt_sl2Rho_zero :
    HasFDerivAt (fun q : M4 ↦ sl2Rho q.1.1.1 q.1.1.2) (0 : M4 →L[ℝ] ℝ) 0 := by
  have hsq : HasFDerivAt (fun q : M4 ↦ 1 + q.1.1.1 ^ 2 + q.1.1.2 ^ 2) (0 : M4 →L[ℝ] ℝ) 0 := by
    have h := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : M4)).fun_add
      ((πx.hasFDerivAt (x := 0)).fun_mul (πx.hasFDerivAt (x := 0)))).fun_add
      ((πy.hasFDerivAt (x := 0)).fun_mul (πy.hasFDerivAt (x := 0)))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [πx, πy])
    simp [sq, πx, πy]
  refine (hsq.sqrt (by norm_num)).congr_fderiv ?_
  simp

private theorem hasMFDerivAt_mul_left_one (g : GroupA9) :
    HasMFDerivAt I4A9 I4A9 (g * ·) 1 (mulLeftDerivAtOne g) := by
  let p := g.sl2; let r₁ := sl2Rho p.x p.y
  have hcθ : HasFDerivAt (fun q : M4 ↦ Real.cos q.1.2) (0 : M4 →L[ℝ] ℝ) 0 := by
    refine ((Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : M4) πθ.hasFDerivAt).congr_fderiv ?_
    simp
  have hsθ : HasFDerivAt (fun q : M4 ↦ Real.sin q.1.2) πθ 0 := by
    refine ((Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : M4) πθ.hasFDerivAt).congr_fderiv ?_
    simp
  have hx := ((((πx.hasFDerivAt (x := 0)).const_mul (Real.cos p.θ)).fun_sub
    ((πy.hasFDerivAt (x := 0)).const_mul (Real.sin p.θ))).const_mul r₁).fun_add
      (hasFDerivAt_sl2Rho_zero.fun_mul ((hcθ.mul_const p.x).fun_add (hsθ.mul_const p.y)))
  have hy := ((((πx.hasFDerivAt (x := 0)).const_mul (Real.sin p.θ)).fun_add
    ((πy.hasFDerivAt (x := 0)).const_mul (Real.cos p.θ))).const_mul r₁).fun_add
      (hasFDerivAt_sl2Rho_zero.fun_mul (((hsθ.neg).mul_const p.x).fun_add (hcθ.mul_const p.y)))
  have ha := ((πx.hasFDerivAt (x := 0)).const_mul p.x).fun_add
    ((πy.hasFDerivAt (x := 0)).const_mul p.y)
  have hb := ((πx.hasFDerivAt (x := 0)).const_mul p.y).fun_sub
    ((πy.hasFDerivAt (x := 0)).const_mul p.x)
  have hsumθ := (hasFDerivAt_const (𝕜 := ℝ) p.θ (0 : M4)).fun_add (πθ.hasFDerivAt (x := 0))
  have hcpq := (Real.hasDerivAt_cos (p.θ + 0)).comp_hasFDerivAt (0 : M4) hsumθ
  have hspq := (Real.hasDerivAt_sin (p.θ + 0)).comp_hasFDerivAt (0 : M4) hsumθ
  have hquot := hasFDerivAt_div_of_eq_zero ((hb.fun_mul hcpq).fun_sub (ha.fun_mul hspq))
    (((hasFDerivAt_sl2Rho_zero.const_mul r₁).fun_add (ha.fun_mul hcpq)).fun_add (hb.fun_mul hspq))
    (by simp [πx, πy, πθ]) (by simp [πx, πy, πθ, r₁, sl2Rho_ne_zero])
  have hθ := ((hasFDerivAt_const (𝕜 := ℝ) p.θ (0 : M4)).fun_add (πθ.hasFDerivAt (x := 0))).fun_add
    hquot.arctan
  have hz := (hasFDerivAt_const (𝕜 := ℝ) g.z (0 : M4)).fun_add (πz.hasFDerivAt (x := 0))
  have htot : HasFDerivAt (fun q : M4 ↦ toProd (g * toProd.symm q)) (mulLeftDerivAtOne g)
      (toProd (1 : GroupA9)) := by
    change HasFDerivAt (fun q : M4 ↦ toProd (g * toProd.symm q)) (mulLeftDerivAtOne g) 0
    refine ((((hx.prodMk hy).prodMk hθ).prodMk hz).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_)
    · rfl
    · simp [mulLeftDerivAtOne_apply, p, r₁, πx, πy, πθ]
    · simp [mulLeftDerivAtOne_apply, p, r₁, πx, πy, πθ]; ring
    · simp [mulLeftDerivAtOne_apply, p, r₁, πx, πy, πθ, div_eq_inv_mul, sl2Rho_ne_zero]; ring
    · simp [mulLeftDerivAtOne_apply, πz]
  rw [show (g * ·) = toProd.symm ∘ (fun q : M4 ↦ toProd (g * toProd.symm q)) ∘ toProd from rfl]
  exact htot.hasMFDerivAt

/-- Evaluation of left-invariant vector fields on `GroupA9` in model coordinates. -/
theorem tangentSpaceCastModel_mulInvariantVectorField
    (w : GroupLieAlgebra I4A9 GroupA9) (g : GroupA9) :
    tangentSpaceCastModel I4A9 g (mulInvariantVectorField w g) =
      mulLeftDerivAtOne g (tangentSpaceCastModel I4A9 (1 : GroupA9) w) :=
  congrArg (fun L : TangentSpace I4A9 (1 : GroupA9) →L[ℝ] TangentSpace I4A9 (g * 1) ↦
    tangentSpaceCastModel I4A9 (g * 1) (L w)) (hasMFDerivAt_mul_left_one g).mfderiv

private def mivA9DerivAtZero (w₀ : M4) : M4 →L[ℝ] M4 :=
  let vx := w₀.1.1.1; let vy := w₀.1.1.2; let vθ := w₀.1.2
  (((vθ • πy - vy • πθ).prod (vx • πθ - vθ • πx)).prod (vx • πy - vy • πx)).prod 0

private theorem mivA9DerivAtZero_apply (w₀ dp : M4) :
    mivA9DerivAtZero w₀ dp =
      (((w₀.1.2 * dp.1.1.2 - w₀.1.1.2 * dp.1.2, w₀.1.1.1 * dp.1.2 - w₀.1.2 * dp.1.1.1),
        w₀.1.1.1 * dp.1.1.2 - w₀.1.1.2 * dp.1.1.1), 0) := by
  simp [mivA9DerivAtZero, πx, πy, πθ]

private theorem hasFDerivAt_mulInvariantVectorField_zero (w : GroupLieAlgebra I4A9 GroupA9) :
    HasFDerivAt (fun p : M4 ↦ tangentSpaceCastModel I4A9 (toProd.symm p)
        (mulInvariantVectorField w (toProd.symm p)))
      (mivA9DerivAtZero (tangentSpaceCastModel I4A9 (1 : GroupA9) w)) 0 := by
  set w₀ : M4 := tangentSpaceCastModel I4A9 (1 : GroupA9) w
  rw [show (fun p : M4 ↦ tangentSpaceCastModel I4A9 (toProd.symm p)
        (mulInvariantVectorField w (toProd.symm p))) =
      fun p : M4 ↦ mulLeftDerivAtOne (toProd.symm p) w₀ from
    funext fun p ↦ tangentSpaceCastModel_mulInvariantVectorField w (toProd.symm p)]
  have hcθ : HasFDerivAt (fun p : M4 ↦ Real.cos p.1.2) (0 : M4 →L[ℝ] ℝ) 0 := by
    refine ((Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : M4) πθ.hasFDerivAt).congr_fderiv ?_
    simp
  have hsθ : HasFDerivAt (fun p : M4 ↦ Real.sin p.1.2) πθ 0 := by
    refine ((Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : M4) πθ.hasFDerivAt).congr_fderiv ?_
    simp
  have hx := (hasFDerivAt_sl2Rho_zero.fun_mul
    ((hcθ.mul_const w₀.1.1.1).fun_sub (hsθ.mul_const w₀.1.1.2))).fun_add
      ((πy.hasFDerivAt (x := 0)).mul_const w₀.1.2)
  have hy := (hasFDerivAt_sl2Rho_zero.fun_mul
    ((hsθ.mul_const w₀.1.1.1).fun_add (hcθ.mul_const w₀.1.1.2))).fun_sub
      ((πx.hasFDerivAt (x := 0)).mul_const w₀.1.2)
  have hN := ((((πy.hasFDerivAt (x := 0)).fun_mul hcθ).fun_sub
    ((πx.hasFDerivAt (x := 0)).fun_mul hsθ)).mul_const w₀.1.1.1).fun_sub
      ((((πx.hasFDerivAt (x := 0)).fun_mul hcθ).fun_add
        ((πy.hasFDerivAt (x := 0)).fun_mul hsθ)).mul_const w₀.1.1.2)
  have hquot := hasFDerivAt_div_of_eq_zero hN hasFDerivAt_sl2Rho_zero (by simp) (by simp)
  have hθ := (hasFDerivAt_const (𝕜 := ℝ) w₀.1.2 (0 : M4)).fun_add hquot
  refine ((((hx.prodMk hy).prodMk hθ).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) w₀.2 (0 : M4))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv
        (ContinuousLinearMap.ext fun dp ↦ Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl)
  · rw [mulLeftDerivAtOne_apply]; rfl
  · simp [mivA9DerivAtZero_apply, πx, πy, πθ]; ring
  · simp [mivA9DerivAtZero_apply, πx, πy, πθ]
  · simp [mivA9DerivAtZero_apply, πx, πy, πθ]

/-- Exact Lie bracket formula on `GroupLieAlgebra I4A9 GroupA9`. -/
theorem bracket_ofProd (u₁ : (ℝ × ℝ) × ℝ) (ζ₁ : ℝ) (u₂ : (ℝ × ℝ) × ℝ) (ζ₂ : ℝ) :
    ⁅ofProd u₁ ζ₁, ofProd u₂ ζ₂⁆ =
      ofProd ((2 * (u₁.1.2 * u₂.2 - u₁.2 * u₂.1.2), 2 * (u₁.2 * u₂.1.1 - u₁.1.1 * u₂.2)),
        2 * (u₁.1.2 * u₂.1.1 - u₁.1.1 * u₂.1.2)) 0 := by
  let f := toProdDiffeomorph.symm
  let v₁ : GroupLieAlgebra I4A9 GroupA9 := ofProd u₁ ζ₁
  let v₂ : GroupLieAlgebra I4A9 GroupA9 := ofProd u₂ ζ₂
  apply (tangentSpaceCastModel I4A9 (1 : GroupA9)).injective
  rw [tangentSpaceCastModel_ofProd]
  let V₁ : M4 → M4 := fun p ↦
    tangentSpaceCastModel I4A9 (toProd.symm p) (mulInvariantVectorField v₁ (toProd.symm p))
  let V₂ : M4 → M4 := fun p ↦
    tangentSpaceCastModel I4A9 (toProd.symm p) (mulInvariantVectorField v₂ (toProd.symm p))
  have hbr : tangentSpaceCastModel I4A9 (1 : GroupA9) ⁅v₁, v₂⁆ =
      VectorField.lieBracket ℝ V₁ V₂ 0 := by
    have hpull := VectorField.mpullback_mlieBracket (I := I4A9) (I' := I4A9) (n := ∞) (f := f)
      (V := mulInvariantVectorField v₁) (W := mulInvariantVectorField v₂) (x₀ := (0 : M4))
      (mdifferentiableAt_mulInvariantVectorField v₁)
      (mdifferentiableAt_mulInvariantVectorField v₂) f.contMDiff.contMDiffAt (by simp)
    have hmf_inv (x : M4) (u : TangentSpace I4A9 (f x)) :
        (mfderiv I4A9 I4A9 f x).inverse u = tangentSpaceCastModel I4A9 (f x) u := by
      have hl : (mfderiv I4A9 I4A9 toProdDiffeomorph (f x)).comp (mfderiv I4A9 I4A9 f x) =
          ContinuousLinearMap.id ℝ _ := by
        ext u'; exact f.mfderiv_symm_apply_mfderiv_apply (by simp) x u'
      have hr : (mfderiv I4A9 I4A9 f x).comp (mfderiv I4A9 I4A9 toProdDiffeomorph (f x)) =
          ContinuousLinearMap.id ℝ _ := by
        ext u'; exact f.mfderiv_apply_mfderiv_symm_apply (by simp) x u'
      rw [ContinuousLinearMap.inverse_eq hr hl]
      exact congrArg (fun L ↦ L u) (ContinuousLinearMap.id ℝ M4).mfderiv_eq
    rw [show VectorField.mpullback I4A9 I4A9 f (VectorField.mlieBracket I4A9
        (mulInvariantVectorField v₁) (mulInvariantVectorField v₂)) 0 =
        tangentSpaceCastModel I4A9 (1 : GroupA9) ⁅v₁, v₂⁆ from hmf_inv 0 _,
      show VectorField.mpullback I4A9 I4A9 f (mulInvariantVectorField v₁) = V₁ from
        funext fun x ↦ hmf_inv x _,
      show VectorField.mpullback I4A9 I4A9 f (mulInvariantVectorField v₂) = V₂ from
        funext fun x ↦ hmf_inv x _] at hpull
    let V₁' : Π x : M4, TangentSpace I4A9 x := V₁
    let V₂' : Π x : M4, TangentSpace I4A9 x := V₂
    have h := VectorField.mlieBracketWithin_eq_lieBracketWithin
      (𝕜 := ℝ) (E := M4) (s := Set.univ) (V := V₁') (W := V₂')
    rw [VectorField.mlieBracketWithin_univ, VectorField.lieBracketWithin_univ] at h
    exact hpull.trans (congrFun h 0)
  rw [hbr, VectorField.lieBracket, (hasFDerivAt_mulInvariantVectorField_zero v₁).fderiv,
    (hasFDerivAt_mulInvariantVectorField_zero v₂).fderiv]
  have hV₁0 : V₁ 0 = (u₁, ζ₁) := by
    change tangentSpaceCastModel I4A9 1 (mulInvariantVectorField v₁ 1) = _
    rw [mulInvariantVectorField_one]; rfl
  have hV₂0 : V₂ 0 = (u₂, ζ₂) := by
    change tangentSpaceCastModel I4A9 1 (mulInvariantVectorField v₂ 1) = _
    rw [mulInvariantVectorField_one]; rfl
  rw [hV₁0, hV₂0]
  simp only [v₁, v₂, tangentSpaceCastModel_ofProd, mivA9DerivAtZero_apply, Prod.mk_sub_mk, sub_zero]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl <;> ring

end GroupA9

private def a9Fin4LinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) where
  toFun f := ((((1 / 2 : ℝ) * f 0, (1 / 2 : ℝ) * f 1), (1 / 2 : ℝ) * f 2), f 3)
  map_add' f g := by refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl <;> simp <;> ring
  map_smul' c f := by refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl <;> simp <;> ring
  invFun x := ![2 * x.1.1.1, 2 * x.1.1.2, 2 * x.1.2, x.2]
  left_inv f := by ext i; fin_cases i <;> simp
  right_inv x := by refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl <;> simp

/-- Canonical 4-element basis `(X₀, X₁, X₂, X₃)` of `GroupLieAlgebra I4A9 GroupA9` (`U3S1`). -/
def basisA9 : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4A9 GroupA9) :=
  (Pi.basisFun ℝ (Fin 4)).map (a9Fin4LinearEquiv.trans GroupA9.ofProdEquiv.toLinearEquiv)

theorem basisA9_zero : basisA9 0 = GroupA9.ofProd (((1 / 2 : ℝ), 0), 0) 0 := by
  simp [basisA9, a9Fin4LinearEquiv, GroupA9.ofProd]
theorem basisA9_one : basisA9 1 = GroupA9.ofProd ((0, (1 / 2 : ℝ)), 0) 0 := by
  simp [basisA9, a9Fin4LinearEquiv, GroupA9.ofProd]
theorem basisA9_two : basisA9 2 = GroupA9.ofProd ((0, 0), (1 / 2 : ℝ)) 0 := by
  simp [basisA9, a9Fin4LinearEquiv, GroupA9.ofProd]
theorem basisA9_three : basisA9 3 = GroupA9.ofProd ((0, 0), 0) 1 := by
  simp [basisA9, a9Fin4LinearEquiv, GroupA9.ofProd]
@[simp] theorem basisA9_repr_ofProd (u : (ℝ × ℝ) × ℝ) (ζ : ℝ) (i : Fin 4) :
    basisA9.repr (GroupA9.ofProd u ζ) i = ![2 * u.1.1, 2 * u.1.2, 2 * u.2, ζ] i := by
  fin_cases i <;> simp [basisA9, a9Fin4LinearEquiv, GroupA9.ofProd]

@[simp] theorem bracket_basisA9_zero_one : ⁅basisA9 0, basisA9 1⁆ = -basisA9 2 := by
  rw [basisA9_zero, basisA9_one, basisA9_two, GroupA9.bracket_ofProd, GroupA9.ofProd_def,
    GroupA9.ofProd_def, ← map_neg]; congr 1; norm_num
@[simp] theorem bracket_basisA9_one_zero : ⁅basisA9 1, basisA9 0⁆ = basisA9 2 := by
  rw [← lie_skew, bracket_basisA9_zero_one, neg_neg]
@[simp] theorem bracket_basisA9_one_two : ⁅basisA9 1, basisA9 2⁆ = basisA9 0 := by
  rw [basisA9_one, basisA9_two, basisA9_zero, GroupA9.bracket_ofProd]; congr 1; norm_num
@[simp] theorem bracket_basisA9_two_one : ⁅basisA9 2, basisA9 1⁆ = -basisA9 0 := by
  rw [← lie_skew, bracket_basisA9_one_two]
@[simp] theorem bracket_basisA9_two_zero : ⁅basisA9 2, basisA9 0⁆ = basisA9 1 := by
  rw [basisA9_two, basisA9_zero, basisA9_one, GroupA9.bracket_ofProd]; congr 1; norm_num
@[simp] theorem bracket_basisA9_zero_two : ⁅basisA9 0, basisA9 2⁆ = -basisA9 1 := by
  rw [← lie_skew, bracket_basisA9_two_zero]
@[simp] theorem bracket_basisA9_three_right (i : Fin 4) : ⁅basisA9 i, basisA9 3⁆ = 0 := by
  fin_cases i
  · rw [Fin.zero_eta, basisA9_zero, basisA9_three, GroupA9.bracket_ofProd]
    simp [GroupA9.ofProd_def]
  · rw [Fin.mk_one, basisA9_one, basisA9_three, GroupA9.bracket_ofProd]
    simp [GroupA9.ofProd_def]
  · change ⁅basisA9 2, basisA9 3⁆ = 0
    rw [basisA9_two, basisA9_three, GroupA9.bracket_ofProd]; simp [GroupA9.ofProd_def]
  · exact lie_self _
@[simp] theorem bracket_basisA9_three_left (i : Fin 4) : ⁅basisA9 3, basisA9 i⁆ = 0 := by
  rw [← lie_skew, bracket_basisA9_three_right, neg_zero]

/-- Structure constants `c_{ij}^k` of `GroupA9` in `basisA9`. -/
def a9StructConst : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 2 => -1 | 1, 0, 2 => 1 | 1, 2, 0 => 1 | 2, 1, 0 => -1
  | 2, 0, 1 => 1 | 0, 2, 1 => -1 | _, _, _ => 0

/-- Expansion of every Lie bracket `⁅basisA9 i, basisA9 j⁆` in terms of `a9StructConst`. -/
theorem bracket_basisA9_eq_sum (i j : Fin 4) :
    ⁅basisA9 i, basisA9 j⁆ = ∑ k : Fin 4, a9StructConst i j k • basisA9 k := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, a9StructConst]

/-- The tangent Lie algebra of `GroupA9` (`SL₂(ℝ)~ × ℝ`) is unimodular. -/
instance instIsUnimodularGroupA9 :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I4A9 GroupA9) where
  trace_ad_eq_zero X := by
    obtain ⟨⟨u, ζ⟩, rfl⟩ : ∃ x : ((ℝ × ℝ) × ℝ) × ℝ, GroupA9.ofProdEquiv x = X :=
      ⟨GroupA9.ofProdEquiv.symm X, GroupA9.ofProdEquiv.apply_symm_apply X⟩
    rw [show GroupA9.ofProdEquiv (u, ζ) = GroupA9.ofProd u ζ from rfl,
      LinearMap.trace_eq_matrix_trace ℝ basisA9, Matrix.trace, Fin.sum_univ_four]
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply,
      basisA9_zero, basisA9_one, basisA9_two, basisA9_three, GroupA9.bracket_ofProd]

end Papers.arxiv_1501_00793

end
