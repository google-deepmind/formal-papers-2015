module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "A
   Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector
   Lyapunov Functions", arXiv:1501.05266v2, https://arxiv.org/abs/1501.05266v2. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.CompactCertificate
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import TauCeti.Analysis.MvPolynomial.Jacobian

import PaperLib.Optimization.Control.Passivity.LocalLaSalle

/-!
# Lyapunov Stability, Regions of Attraction, and Putinar's Positivstellensatz

Formalization of Section II (*Basic Concepts and Background*) of Soumya Kundu and Marian Anghel,
"A Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector
Lyapunov Functions", `arXiv:1501.05266v2` (`acc_v7.tex`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1501_05266.polyFieldEval`, `Papers.arxiv_1501_05266.polyGradEval`,
  `Papers.arxiv_1501_05266.polyLieDeriv`, `Papers.arxiv_1501_05266.polySublevelSet`,
  `Papers.arxiv_1501_05266.polySublevelLt`: polynomial vector field and gradient evaluation on
  `EuclideanSpace ℝ (Fin n)`, polynomial Lie derivative, Fréchet-derivative and local Lipschitz
  APIs, and polynomial sublevel sets.
* `Papers.arxiv_1501_05266.IsEquilibriumOrigin`,
  `Papers.arxiv_1501_05266.IsLyapunovStableOrigin`,
  `Papers.arxiv_1501_05266.IsAsympStableOrigin`: equilibrium and Lyapunov/asymptotic stability
  at the origin on `EuclideanSpace ℝ (Fin n)`, matching `ODE.IsLyapunovStableOn` and
  `ODE.IsAsympStableOn`.
* `Papers.arxiv_1501_05266.lyapunovStability_hasFDerivAt`,
  `Papers.arxiv_1501_05266.asympStability_hasFDerivAt`,
  `Papers.arxiv_1501_05266.lyapunovStability_of_contDiffOn`,
  `Papers.arxiv_1501_05266.asympStability_of_contDiffOn`: Lyapunov stability and asymptotic
  stability theorems with local forward trajectory existence and uniqueness.
* `Papers.arxiv_1501_05266.roaSublevel`, `Papers.arxiv_1501_05266.normalizedLyapunov`,
  `Papers.arxiv_1501_05266.trueROA`,
  `Papers.arxiv_1501_05266.roaEstimate_forwardInvariant_and_subset_trueROA`,
  `Papers.arxiv_1501_05266.roaEstimate_normalized_unit_sublevel`,
  `Papers.arxiv_1501_05266.roaEstimate_of_contDiffOn`: Lyapunov sublevel region-of-attraction
  (ROA) forward invariance, convergence, and unit-level scaling.
* `Papers.arxiv_1501_05266.IsSOSPoly`, `Papers.arxiv_1501_05266.sosSet`,
  `Papers.arxiv_1501_05266.quadraticModuleFin`,
  `Papers.arxiv_1501_05266.putinarPositivstellensatz_compact_certificate`,
  `Papers.arxiv_1501_05266.putinar_exists_sos_repr`,
  `Papers.arxiv_1501_05266.asympStability_of_poly_lyapunov`,
  `Papers.arxiv_1501_05266.asympStability_of_quadraticModuleFin_lyapunov`,
  `Papers.arxiv_1501_05266.asympStability_of_polySublevelLt_sos`: SOS polynomials, finitely
  generated quadratic modules, compact-certificate Putinar Positivstellensatz, and SOS Lyapunov
  stability certificates.
* `Papers.arxiv_1501_05266.planarLinearDecay_sos_witness`: concrete `EuclideanSpace ℝ (Fin 2)`
  polynomial ODE stability and ROA witness.

## Source correspondence

Corresponds to `acc_v7.tex`, Section II (Sections II-A and II-B,
lines 137–245):
* Section II-A, Eq. (1) and Definition 1 / Eq. (2) (lines 147–164): `IsEquilibriumOrigin`,
  `IsLyapunovStableOrigin`, `IsAsympStableOrigin`, `isAsympStableOrigin_iff_norm`.
* Section II-A, Theorem 1 and Eqs. (3a)–(3c) (lines 167–176): `lyapunovStability_hasFDerivAt`,
  `asympStability_hasFDerivAt`, `lyapunovStability_of_contDiffOn`,
  `asympStability_of_contDiffOn`.
* Section II-A, Eqs. (4a)–(5b) (lines 184–198): `roaSublevel`, `normalizedLyapunov`,
  `trueROA`, `roaEstimate_forwardInvariant_and_subset_trueROA`,
  `roaEstimate_normalized_unit_sublevel`, `roaEstimate_of_contDiffOn`.
* Section II-B, Definition 2 / Eq. (6) and Eqs. (7a)–(7b) (lines 205–223): `IsSOSPoly`, `sosSet`,
  `isSOSPoly_iff_exists_sum_sq`, `asympStability_of_poly_lyapunov`,
  `asympStability_of_quadraticModuleFin_lyapunov`, `asympStability_of_polySublevelLt_sos`.
* Section II-B, Definition 3 and Theorem 2 / Eqs. (8a)–(8b) (lines 226–243):
  `quadraticModuleFin`, `mem_quadraticModuleFin_iff`,
  `putinarPositivstellensatz_compact_certificate`, `putinar_exists_sos_repr`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology PaperLib

namespace Papers.arxiv_1501_05266

/-! ### 1. Polynomial vector fields, gradients, Lie derivatives, and sublevel sets -/

section PolynomialDynamics

variable {n : ℕ}

/-- Evaluation of a tuple of `n` multivariate polynomials as a vector field on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyFieldEval (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (f i))

/-- Definitional equality for `polyFieldEval`. -/
theorem polyFieldEval_def (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyFieldEval f x = WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (f i)) := rfl

/-- Coordinate evaluation of `polyFieldEval`. -/
@[simp, grind =]
theorem polyFieldEval_apply (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    polyFieldEval f x i = MvPolynomial.eval x (f i) := rfl

/-- Evaluation of the formal gradient of `V : MvPolynomial (Fin n) ℝ` as a vector in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyGradEval (V : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (MvPolynomial.pderiv i V))

/-- Definitional equality for `polyGradEval`. -/
theorem polyGradEval_def (V : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyGradEval V x = WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (MvPolynomial.pderiv i V)) := rfl

/-- Coordinate evaluation of `polyGradEval`. -/
@[simp, grind =]
theorem polyGradEval_apply (V : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    polyGradEval V x i = MvPolynomial.eval x (MvPolynomial.pderiv i V) := rfl

/-- Formal Lie derivative $\nabla V(x)^T f(x)$ of a polynomial `V` along a polynomial vector
field `f`. -/
noncomputable def polyLieDeriv (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.pderiv i V * f i

/-- Definitional equality for `polyLieDeriv`. -/
theorem polyLieDeriv_def (V : MvPolynomial (Fin n) ℝ) (f : Fin n → MvPolynomial (Fin n) ℝ) :
    polyLieDeriv V f = ∑ i : Fin n, MvPolynomial.pderiv i V * f i := rfl

/-- Pointwise evaluation of `polyLieDeriv V f`. -/
@[simp, grind =]
theorem eval_polyLieDeriv (V : MvPolynomial (Fin n) ℝ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (polyLieDeriv V f) =
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) * MvPolynomial.eval x (f i) := by
  simp [polyLieDeriv]

/-- Evaluation of any multivariate polynomial on `EuclideanSpace ℝ (Fin n)` is smooth. -/
theorem contDiff_eval_euclidean (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hproj

/-- Evaluation of a polynomial on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_eval_euclidean (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) :=
  (contDiff_eval_euclidean p).continuous

/-- Fréchet differentiability of `MvPolynomial.eval` on `EuclideanSpace ℝ (Fin n)` with explicit
coordinate derivative. -/
theorem hasFDerivAt_eval_euclidean (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y p)
      (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
        EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  have h1 := (MvPolynomial.hasFDerivAt_eval p (EuclideanSpace.equiv (Fin n) ℝ x)).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext v
  simp [PiLp.coe_continuousLinearEquiv]

/-- Inner product with `polyGradEval V x` equals the Fréchet derivative of `V` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem inner_polyGradEval_eq_fderiv (V : MvPolynomial (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (polyGradEval V x) v =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y V) x v := by
  rw [PiLp.inner_apply, MvPolynomial.fderiv_eval_euclidean_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, polyGradEval_apply, mul_comm]

/-- Evaluation of `polyLieDeriv V f` coincides with the directional Fréchet derivative of `V`
along `polyFieldEval f`. -/
theorem eval_polyLieDeriv_eq_fderiv (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval x (polyLieDeriv V f) =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y V) x
        (polyFieldEval f x) := by
  rw [eval_polyLieDeriv, MvPolynomial.fderiv_eval_euclidean_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyFieldEval_apply]

/-- Evaluation of `polyLieDeriv V f` coincides with the Euclidean inner product of `polyGradEval`
and `polyFieldEval`. -/
theorem eval_polyLieDeriv_eq_inner (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval x (polyLieDeriv V f) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (polyGradEval V x) (polyFieldEval f x) := by
  rw [eval_polyLieDeriv_eq_fderiv, inner_polyGradEval_eq_fderiv]

/-- Additivity of `polyFieldEval` in the polynomial vector field. -/
theorem polyFieldEval_add (f g : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyFieldEval (f + g) x = polyFieldEval f x + polyFieldEval g x := by
  ext i
  simp

/-- Additivity of `polyLieDeriv` in the polynomial vector field. -/
theorem polyLieDeriv_add_field (V : MvPolynomial (Fin n) ℝ)
    (f g : Fin n → MvPolynomial (Fin n) ℝ) :
    polyLieDeriv V (f + g) = polyLieDeriv V f + polyLieDeriv V g := by
  simp only [polyLieDeriv_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Along a trajectory `x` satisfying $\dot{x}(t) = f(x(t))$, the time derivative of
`t ↦ MvPolynomial.eval (x t) V` equals `MvPolynomial.eval (x t) (polyLieDeriv V f)`. -/
theorem hasDerivWithinAt_eval_along_ode (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (polyFieldEval f (x t)) s t) :
    HasDerivWithinAt (fun u ↦ MvPolynomial.eval (x u) V)
      (MvPolynomial.eval (x t) (polyLieDeriv V f)) s t := by
  have hfd := hasFDerivAt_eval_euclidean V (x t)
  rw [eval_polyLieDeriv_eq_fderiv, hfd.fderiv]
  exact hfd.comp_hasDerivWithinAt t hx

/-- Polynomial vector fields on `EuclideanSpace ℝ (Fin n)` are smooth. -/
theorem contDiff_polyFieldEval (f : Fin n → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (polyFieldEval f) := by
  have hpi : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ MvPolynomial.eval x (f i)) :=
    contDiff_pi.mpr fun i ↦ contDiff_eval_euclidean (f i)
  have heq : polyFieldEval f = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ MvPolynomial.eval x (f i)) := rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hpi

/-- Polynomial vector fields on `EuclideanSpace ℝ (Fin n)` are continuous. -/
theorem continuous_polyFieldEval (f : Fin n → MvPolynomial (Fin n) ℝ) :
    Continuous (polyFieldEval f) :=
  (contDiff_polyFieldEval f).continuous

/-- Polynomial vector fields on `EuclideanSpace ℝ (Fin n)` are locally Lipschitz everywhere. -/
theorem locallyLipschitz_polyFieldEval (f : Fin n → MvPolynomial (Fin n) ℝ) :
    LocallyLipschitz (polyFieldEval f) :=
  ((contDiff_polyFieldEval f).of_le (by simp)).locallyLipschitz

/-- Polynomial vector fields are locally Lipschitz on every subset `D` of
`EuclideanSpace ℝ (Fin n)`. -/
theorem locallyLipschitzOn_polyFieldEval (f : Fin n → MvPolynomial (Fin n) ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    LocallyLipschitzOn D (polyFieldEval f) :=
  (locallyLipschitz_polyFieldEval f).locallyLipschitzOn

/-- Closed polynomial sublevel set $\{x \in \mathbb{R}^n \mid V(x) \le c\}$. -/
def polySublevelSet (V : MvPolynomial (Fin n) ℝ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x V ≤ c}

/-- Definitional equality for `polySublevelSet`. -/
theorem polySublevelSet_def (V : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    polySublevelSet V c = {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x V ≤ c} := rfl

/-- Membership characterization for `polySublevelSet`. -/
@[simp, grind =]
theorem mem_polySublevelSet_iff {V : MvPolynomial (Fin n) ℝ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polySublevelSet V c ↔ MvPolynomial.eval x V ≤ c := Iff.rfl

/-- Monotonicity of `polySublevelSet` in the level `c`. -/
theorem polySublevelSet_mono {V : MvPolynomial (Fin n) ℝ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    polySublevelSet V c₁ ⊆ polySublevelSet V c₂ := fun _ hx ↦ le_trans hx hc

/-- Every `polySublevelSet V c` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_polySublevelSet (V : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    IsClosed (polySublevelSet V c) :=
  isClosed_le (continuous_eval_euclidean V) continuous_const

/-- The origin belongs to `polySublevelSet V c` whenever `MvPolynomial.eval 0 V ≤ c`. -/
theorem zero_mem_polySublevelSet {V : MvPolynomial (Fin n) ℝ} {c : ℝ}
    (h0 : MvPolynomial.eval (0 : Fin n → ℝ) V ≤ c) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ polySublevelSet V c := by
  simpa [mem_polySublevelSet_iff] using h0

/-- Strict polynomial sublevel domain $\{x \in \mathbb{R}^n \mid p(x) < \beta\}$. -/
def polySublevelLt (p : MvPolynomial (Fin n) ℝ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x p < β}

/-- Definitional equality for `polySublevelLt`. -/
theorem polySublevelLt_def (p : MvPolynomial (Fin n) ℝ) (β : ℝ) :
    polySublevelLt p β = {x : EuclideanSpace ℝ (Fin n) | MvPolynomial.eval x p < β} := rfl

/-- Membership characterization for `polySublevelLt`. -/
@[simp, grind =]
theorem mem_polySublevelLt_iff {p : MvPolynomial (Fin n) ℝ} {β : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polySublevelLt p β ↔ MvPolynomial.eval x p < β := Iff.rfl

/-- Every `polySublevelLt p β` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_polySublevelLt (p : MvPolynomial (Fin n) ℝ) (β : ℝ) :
    IsOpen (polySublevelLt p β) :=
  isOpen_lt (continuous_eval_euclidean p) continuous_const

/-- The origin belongs to the interior of `polySublevelLt p β` when `eval 0 p < β`. -/
theorem zero_mem_interior_polySublevelLt {p : MvPolynomial (Fin n) ℝ} {β : ℝ}
    (h0 : MvPolynomial.eval (0 : Fin n → ℝ) p < β) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (polySublevelLt p β) := by
  rw [(isOpen_polySublevelLt p β).interior_eq]
  simpa [mem_polySublevelLt_iff] using h0

end PolynomialDynamics

/-! ### 2. Origin equilibrium and Lyapunov / asymptotic stability -/

section StabilityDefs

variable {n : ℕ}

/-- The origin $0 \in \mathbb{R}^n$ is an equilibrium point of $\dot{x} = f(x)$. -/
def IsEquilibriumOrigin (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  f 0 = 0

/-- Definitional equality for `IsEquilibriumOrigin`. -/
theorem isEquilibriumOrigin_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsEquilibriumOrigin f = (f 0 = 0) := rfl

/-- Characterization of `IsEquilibriumOrigin`. -/
@[simp, grind =]
theorem isEquilibriumOrigin_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsEquilibriumOrigin f ↔ f 0 = 0 := Iff.rfl

/-- If $f(0) = 0$ and $0 \in D$, the constant zero trajectory is a global forward ODE
solution in `D`. -/
theorem const_zero_isGlobalForwardODESol
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hf0 : IsEquilibriumOrigin f) (h0D : 0 ∈ D) :
    ODE.IsGlobalForwardODESol f D 0 (fun _ ↦ 0) :=
  ODE.isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ h0D, fun t _ ↦ by
    rw [isEquilibriumOrigin_iff.mp hf0]
    exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin n))⟩

/-- Lyapunov stability of the origin on `D`, wrapping `ODE.IsLyapunovStableOn f D 0`. -/
def IsLyapunovStableOrigin (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ODE.IsLyapunovStableOn f D 0

/-- Definitional equality for `IsLyapunovStableOrigin`. -/
theorem isLyapunovStableOrigin_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsLyapunovStableOrigin f D = ODE.IsLyapunovStableOn f D 0 := rfl

/-- Asymptotic stability of the origin on `D`, wrapping `ODE.IsAsympStableOn f D 0`. -/
def IsAsympStableOrigin (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ODE.IsAsympStableOn f D 0

/-- Definitional equality for `IsAsympStableOrigin`. -/
theorem isAsympStableOrigin_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsAsympStableOrigin f D = ODE.IsAsympStableOn f D 0 := rfl

/-- Norm formulation of `ODE.IsLyapunovStableOn f D 0` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLyapunovStableOn_zero_iff_norm
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} :
    ODE.IsLyapunovStableOn f D 0 ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ D, ‖x₀‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
          ∀ t ≥ (0 : ℝ), ‖x t‖ < ε := by
  simp only [ODE.isLyapunovStableOn_iff, dist_zero_right]

/-- Norm formulation of `IsLyapunovStableOrigin f D`. -/
theorem isLyapunovStableOrigin_iff_norm
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} :
    IsLyapunovStableOrigin f D ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ D, ‖x₀‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
          ∀ t ≥ (0 : ℝ), ‖x t‖ < ε := by
  rw [isLyapunovStableOrigin_def, isLyapunovStableOn_zero_iff_norm]

/-- Equivalence between `ODE.IsAsympStableOn f D 0` and the Euclidean norm formulation
($\forall \varepsilon > 0, \dots$ and $\exists \tilde{\delta} > 0, \|x(0)\|_2 < \tilde{\delta}
\implies \lim_{t \to +\infty} \|x(t)\|_2 = 0$). -/
theorem isAsympStableOn_zero_iff_norm
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} :
    ODE.IsAsympStableOn f D 0 ↔
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ D, ‖x₀‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
          ∀ t ≥ (0 : ℝ), ‖x t‖ < ε) ∧
      ∃ δtilde > (0 : ℝ), ∀ x₀ ∈ D, ‖x₀‖ < δtilde →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
  rw [ODE.isAsympStableOn_iff, isLyapunovStableOn_zero_iff_norm]
  simp only [dist_zero_right]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₅_congr fun _ _ _ _ _ ↦ tendsto_zero_iff_norm_tendsto_zero

/-- Equivalence between `IsAsympStableOrigin f D` and the Euclidean norm formulation. -/
theorem isAsympStableOrigin_iff_norm
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} :
    IsAsympStableOrigin f D ↔
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ ∈ D, ‖x₀‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
          ∀ t ≥ (0 : ℝ), ‖x t‖ < ε) ∧
      ∃ δtilde > (0 : ℝ), ∀ x₀ ∈ D, ‖x₀‖ < δtilde →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
  rw [isAsympStableOrigin_def, isAsympStableOn_zero_iff_norm]

end StabilityDefs

/-! ### 3. Lyapunov stability and asymptotic stability theorems -/

section LyapunovTheorems

variable {n : ℕ}

private lemma exists_open_compact_thickening {E : Type*} [MetricSpace E]
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ Ω := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨∅, isOpen_empty, empty_subset _, by simp⟩
  have hpt : ∀ z ∈ K, ∃ r > (0 : ℝ), closedBall z r ⊆ Ω := fun z hz ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hKΩ hz))
  choose r hr_pos hr_sub using fun z : K ↦ hpt z.1 z.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.1 (r z)) (fun _ ↦ isOpen_ball)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  refine ⟨⋃ z ∈ s, ball z.1 (r z), isOpen_biUnion fun _ _ ↦ isOpen_ball, hs, ?_⟩
  have hcl_sub : closure (⋃ z ∈ s, ball z.1 (r z)) ⊆ ⋃ z ∈ s, closedBall z.1 (r z) :=
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall).closure_subset_iff.mpr
      (iUnion₂_subset fun z hz ↦ subset_iUnion₂_of_subset z hz ball_subset_closedBall)
  exact hcl_sub.trans (iUnion₂_subset fun z _ ↦ hr_sub z)

private lemma localSublevel_subset_ball {E : Type*} [PseudoMetricSpace E]
    {zStar : E} {L : E → ℝ} {r ε : ℝ} (hsphere : ∀ p ∈ Metric.sphere zStar r, ε < L p) :
    Dynamics.localSublevelSet zStar L r ε ⊆ Metric.ball zStar r := fun p hp ↦ by
  rw [Dynamics.mem_localSublevelSet_iff] at hp
  exact hp.1.lt_or_eq.elim id fun heq ↦
    False.elim (not_lt_of_ge hp.2 (hsphere p (Metric.mem_sphere.mpr heq)))

private lemma lasalle_convergence_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D M : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf_lip : LocallyLipschitzOn D f)
    (hM_comp : IsCompact M) (hM_int : M ⊆ interior D)
    (hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (V' x) x)
    (hV0 : Vtilde 0 = 0) (hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x)
    (hstrict : ∀ x ∈ interior D, x ≠ 0 → 0 < -V' x (f x))
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ODE.IsGlobalForwardODESol f D x₀ x)
    (hxM : ∀ t ≥ (0 : ℝ), x t ∈ M) (hanti : AntitoneOn (Vtilde ∘ x) (Ici 0)) :
    Tendsto x atTop (𝓝 0) := by
  have hMD : M ⊆ D := hM_int.trans interior_subset
  refine Dynamics.tendsto_of_local_lasalle hM_comp (hf_lip.mono hMD).continuousOn hxM
    (fun t ht ↦ hx.hasDerivWithinAt ht)
    (fun z hz ↦ (hV' z (hM_int hz)).continuousAt.continuousWithinAt)
    hV0 (fun p hp hne ↦ hVpos p (hM_int hp) hne) hanti fun z_tilde hztM hzd hconst ↦ ?_
  have hd1 : HasDerivWithinAt (Vtilde ∘ z_tilde) (V' (z_tilde 0) (f (z_tilde 0))) (Ici 0) 0 :=
    (hV' (z_tilde 0) (hM_int (hztM 0 le_rfl))).comp_hasDerivWithinAt 0
      (hzd 0 le_rfl).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (Vtilde ∘ z_tilde) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (Vtilde (z_tilde 0))).congr
      (fun s hs ↦ hconst s hs) rfl
  have hderiv0 : V' (z_tilde 0) (f (z_tilde 0)) = 0 :=
    (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hz0_eq : z_tilde 0 = 0 := by_contra fun hne ↦ by
    have hgt := hstrict (z_tilde 0) (hM_int (hztM 0 le_rfl)) hne
    linarith
  have hV0_eq : Vtilde (z_tilde 0) = 0 := by rw [hz0_eq, hV0]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  by_contra hne
  have hpos := hVpos (z_tilde t) (hM_int (hztM t ht)) (Ne.symm hne)
  linarith [hconst t ht]

private lemma lyapunov_ball_trap_exists_and_stay
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hD : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D)
    (hf_lip : LocallyLipschitzOn D f)
    (hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (V' x) x)
    (hV0 : Vtilde 0 = 0) (hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x)
    (hdiss : ∀ x ∈ interior D, 0 ≤ -V' x (f x))
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W ∈ 𝓝 0) :
    ∃ r > (0 : ℝ), ∃ εV > (0 : ℝ), ∃ δ > (0 : ℝ),
      Metric.closedBall 0 r ⊆ W ∩ interior D ∧
      IsCompact (Dynamics.localSublevelSet 0 Vtilde r εV) ∧
      Dynamics.localSublevelSet 0 Vtilde r εV ⊆ Metric.ball 0 r ∧
      (∀ p ∈ Metric.sphere 0 r, εV < Vtilde p) ∧
      Metric.ball 0 δ ⊆ Dynamics.localSublevelSet 0 Vtilde r εV ∧
      (∀ x₀ ∈ Metric.ball 0 δ, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsGlobalForwardODESol f D x₀ x ∧
        (∀ t ≥ (0 : ℝ), x t ∈ Dynamics.localSublevelSet 0 Vtilde r εV) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
          EqOn y x (Ici 0)) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        x₀ ∈ Dynamics.localSublevelSet 0 Vtilde r εV → ODE.IsGlobalForwardODESol f D x₀ x →
        (∀ t ≥ (0 : ℝ), x t ∈ Metric.ball 0 r ∧ Vtilde (x t) ≤ εV) ∧
        AntitoneOn (Vtilde ∘ x) (Ici 0)) := by
  have hV_cont : ContinuousOn Vtilde (interior D) := fun z hz ↦
    (hV' z hz).continuousAt.continuousWithinAt
  obtain ⟨r, hr, εV, hεV, hU_open, h0U, hU_sub, hcb_sub, hK_comp, hsphere⟩ :=
    Dynamics.exists_local_invariant_sublevel hW isOpen_interior hD hV_cont hV0 hVpos
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have hcb_int : Metric.closedBall 0 r ⊆ interior D := hcb_sub.trans inter_subset_right
  have hball_int : Metric.ball 0 r ⊆ interior D := Metric.ball_subset_closedBall.trans hcb_int
  have hK_ball : Dynamics.localSublevelSet 0 Vtilde r εV ⊆ Metric.ball 0 r :=
    localSublevel_subset_ball hsphere
  have hstay : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)),
      x₀ ∈ Dynamics.localSublevelSet 0 Vtilde r εV → ODE.IsGlobalForwardODESol f D x₀ x →
      (∀ t ≥ (0 : ℝ), x t ∈ Metric.ball 0 r ∧ Vtilde (x t) ≤ εV) ∧
      AntitoneOn (Vtilde ∘ x) (Ici 0) := fun x₀ x hx₀ hx ↦ by
    refine Dynamics.localSublevel_forwardInvariant (hV_cont.mono hcb_int) hsphere
      hx.continuousOn (hx.apply_zero ▸ hx₀) fun t ht hxt ↦ ?_
    refine ⟨V' (x t) (f (x t)), ?_, ?_⟩
    · linarith [hdiss (x t) (hball_int hxt)]
    · exact (hV' (x t) (hball_int hxt)).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht)
  refine ⟨r, hr, εV, hεV, δ, hδ, hcb_sub, hK_comp, hK_ball, hsphere,
    hδ_sub.trans hU_sub, fun x₀ hx₀ ↦ ?_, hstay⟩
  have hx₀K : x₀ ∈ Dynamics.localSublevelSet 0 Vtilde r εV := hU_sub (hδ_sub hx₀)
  have hsub_x₀ : {z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | Vtilde z ≤ Vtilde x₀} ⊆
      Dynamics.localSublevelSet 0 Vtilde r εV := fun z hz ↦
    Dynamics.mem_localSublevelSet_iff.mpr
      ⟨(Metric.mem_ball.mp hz.1).le, hz.2.trans (Dynamics.mem_localSublevelSet_iff.mp hx₀K).2⟩
  obtain ⟨x, hx_ball, _, _, huniq_ball⟩ :=
    ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt Metric.isOpen_ball
      (hf_lip.mono (hball_int.trans interior_subset)) hK_comp hK_ball (hK_ball hx₀K)
      hsub_x₀ (fun z hz ↦ hV' z (hball_int hz))
      (fun z hz ↦ by linarith [hdiss z (hball_int hz)])
  have hxD : ODE.IsGlobalForwardODESol f D x₀ x :=
    hx_ball.mono_domain (hball_int.trans interior_subset)
  have hxK : ∀ t ≥ (0 : ℝ), x t ∈ Dynamics.localSublevelSet 0 Vtilde r εV := fun t ht ↦ by
    have hs := (hstay x₀ x hx₀K hxD).1 t ht
    exact Dynamics.mem_localSublevelSet_iff.mpr ⟨(Metric.mem_ball.mp hs.1).le, hs.2⟩
  exact ⟨x, hxD, hxK, fun y hy ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hf_lip hy hxD⟩

/-- **Lyapunov stability theorem (Fréchet-derivative form)**: if `0 ∈ interior D`, `f` is locally
Lipschitz on `D` with `f 0 = 0`, and `Vtilde` is differentiable on `interior D` with
`Vtilde 0 = 0`, positive definite on `interior D`, and nonincreasing along `f`
(`0 ≤ -V' x (f x)`), then `0` is Lyapunov stable on `D` and every sufficiently small initial state
admits a unique global forward solution in `D` staying inside any prescribed ball around `0`. -/
theorem lyapunovStability_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hD : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D)
    (hf_lip : LocallyLipschitzOn D f) (hf0 : IsEquilibriumOrigin f)
    (hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (V' x) x)
    (hV0 : Vtilde 0 = 0) (hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x)
    (hdiss : ∀ x ∈ interior D, 0 ≤ -V' x (f x)) :
    IsLyapunovStableOrigin f D ∧ ODE.IsGlobalForwardODESol f D 0 (fun _ ↦ 0) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
        x₀ ∈ interior D ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol f D x₀ x ∧ (∀ t ≥ (0 : ℝ), ‖x t‖ < ε) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
            EqOn y x (Ici 0) := by
  have hstab : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
      x₀ ∈ interior D ∧
      (∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x ∧
        (∀ t ≥ (0 : ℝ), ‖x t‖ < ε) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
          EqOn y x (Ici 0)) ∧
      (∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
        ∀ t ≥ (0 : ℝ), ‖x t‖ < ε) := fun ε hε ↦ by
    obtain ⟨r, _, εV, _, δ, hδ, hcb_sub, _, hK_ball, _, hδK, hex, hstay⟩ :=
      lyapunov_ball_trap_exists_and_stay hD hf_lip hV' hV0 hVpos hdiss (Metric.ball_mem_nhds 0 hε)
    have hball_eps : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖p‖ < ε := fun p hp ↦ by
      have hp_cb : p ∈ Metric.closedBall 0 r := Metric.ball_subset_closedBall hp
      simpa [Metric.mem_ball, dist_zero_right] using (hcb_sub hp_cb).1
    refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
    have hx₀_ball : x₀ ∈ Metric.ball 0 δ := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
    have hx₀K : x₀ ∈ Dynamics.localSublevelSet 0 Vtilde r εV := hδK hx₀_ball
    obtain ⟨x, hxD, hxK, huniq⟩ := hex x₀ hx₀_ball
    refine ⟨(hcb_sub.trans inter_subset_right) (Metric.ball_subset_closedBall (hK_ball hx₀K)),
      ⟨x, hxD, fun t ht ↦ hball_eps _ (hK_ball (hxK t ht)), huniq⟩,
      fun y hy t ht ↦ hball_eps _ ((hstay x₀ y hx₀K hy).1 t ht).1⟩
  refine ⟨isLyapunovStableOrigin_iff_norm.mpr fun ε hε ↦ ?_,
    const_zero_isGlobalForwardODESol hf0 (interior_subset hD), fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hprop⟩ := hstab ε hε
    exact ⟨δ, hδ, fun x₀ _ hx₀ x hx t ht ↦ (hprop x₀ hx₀).2.2 x hx t ht⟩
  · obtain ⟨δ, hδ, hprop⟩ := hstab ε hε
    exact ⟨δ, hδ, fun x₀ hx₀ ↦ ⟨(hprop x₀ hx₀).1, (hprop x₀ hx₀).2.1⟩⟩

/-- **Lyapunov asymptotic stability theorem (Fréchet-derivative form)**: under the hypotheses of
`lyapunovStability_hasFDerivAt` plus strict dissipation `0 < -V' x (f x)` on `interior D \ {0}`,
the origin is asymptotically stable on `D`, and every initial state in a ball around `0` admits a
unique global forward ODE solution in `D` converging to `0`. -/
theorem asympStability_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hD : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D)
    (hf_lip : LocallyLipschitzOn D f) (hf0 : IsEquilibriumOrigin f)
    (hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (V' x) x)
    (hV0 : Vtilde 0 = 0) (hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x)
    (hstrict : ∀ x ∈ interior D, x ≠ 0 → 0 < -V' x (f x)) :
    IsAsympStableOrigin f D ∧
      ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
        x₀ ∈ interior D ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol f D x₀ x ∧
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
            EqOn y x (Ici 0) := by
  have hdiss : ∀ x ∈ interior D, 0 ≤ -V' x (f x) := fun x hx ↦ by
    by_cases h0 : x = 0
    · rw [h0, isEquilibriumOrigin_iff.mp hf0, map_zero, neg_zero]
    · exact (hstrict x hx h0).le
  have hlyap := (lyapunovStability_hasFDerivAt hD hf_lip hf0 hV' hV0 hVpos hdiss).1
  obtain ⟨r, _, εV, _, δ, hδ, hcb_sub, hK_comp, hK_ball, _, hδK, hex, hstay⟩ :=
    lyapunov_ball_trap_exists_and_stay hD hf_lip hV' hV0 hVpos hdiss Filter.univ_mem
  have hK_int : Dynamics.localSublevelSet 0 Vtilde r εV ⊆ interior D :=
    hK_ball.trans (Metric.ball_subset_closedBall.trans (hcb_sub.trans inter_subset_right))
  have hconv : ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ x →
        Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := fun x₀ hx₀ x hx ↦ by
    have hx₀_ball : x₀ ∈ Metric.ball 0 δ := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
    have hx₀K : x₀ ∈ Dynamics.localSublevelSet 0 Vtilde r εV := hδK hx₀_ball
    obtain ⟨hstay_ball, hanti⟩ := hstay x₀ x hx₀K hx
    have hxK : ∀ t ≥ (0 : ℝ), x t ∈ Dynamics.localSublevelSet 0 Vtilde r εV := fun t ht ↦
      Dynamics.mem_localSublevelSet_iff.mpr
        ⟨(Metric.mem_ball.mp (hstay_ball t ht).1).le, (hstay_ball t ht).2⟩
    exact tendsto_zero_iff_norm_tendsto_zero.mp <|
      lasalle_convergence_of_hasFDerivAt hf_lip hK_comp hK_int hV' hV0 hVpos hstrict hx hxK hanti
  refine ⟨isAsympStableOrigin_iff_norm.mpr ⟨isLyapunovStableOrigin_iff_norm.mp hlyap,
    δ, hδ, fun x₀ _ hx₀ x hx ↦ hconv x₀ hx₀ x hx⟩, δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_ball : x₀ ∈ Metric.ball 0 δ := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  obtain ⟨x, hxD, _, huniq⟩ := hex x₀ hx₀_ball
  exact ⟨hK_int (hδK hx₀_ball), x, hxD, hconv x₀ hx₀ x hxD, huniq⟩

/-- **Lyapunov stability theorem ($C^1$ form)**: if `0 ∈ interior D`, `f` is locally Lipschitz on
`D` with `f 0 = 0`, and `Vtilde` is continuously differentiable (`ContDiffOn ℝ 1 Vtilde D`),
positive definite on `D`, and satisfies `0 ≤ -fderiv ℝ Vtilde x (f x)` on `D`, then `0` is
Lyapunov stable on `D`. -/
theorem lyapunovStability_of_contDiffOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D)
    (hf_lip : LocallyLipschitzOn D f) (hf0 : IsEquilibriumOrigin f)
    (hV_c1 : ContDiffOn ℝ 1 Vtilde D) (hV0 : Vtilde 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < Vtilde x)
    (hdiss : ∀ x ∈ D, 0 ≤ -fderiv ℝ Vtilde x (f x)) :
    IsLyapunovStableOrigin f D ∧ ODE.IsGlobalForwardODESol f D 0 (fun _ ↦ 0) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
        x₀ ∈ D ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol f D x₀ x ∧ (∀ t ≥ (0 : ℝ), ‖x t‖ < ε) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
            EqOn y x (Ici 0) := by
  have hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (fderiv ℝ Vtilde x) x := fun x hx ↦
    ((hV_c1.differentiableOn one_ne_zero).differentiableAt
      (mem_interior_iff_mem_nhds.mp hx)).hasFDerivAt
  obtain ⟨hstab, hzero, hex⟩ := lyapunovStability_hasFDerivAt hD hf_lip hf0 hV' hV0
    (fun x hx hne ↦ hVpos x (interior_subset hx) hne)
    (fun x hx ↦ hdiss x (interior_subset hx))
  refine ⟨hstab, hzero, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hprop⟩ := hex ε hε
  exact ⟨δ, hδ, fun x₀ hx₀ ↦ ⟨interior_subset (hprop x₀ hx₀).1, (hprop x₀ hx₀).2⟩⟩

/-- **Lyapunov asymptotic stability theorem ($C^1$ form)**: under the hypotheses of
`lyapunovStability_of_contDiffOn` plus strict dissipation `0 < -fderiv ℝ Vtilde x (f x)` on
`D \ {0}`, the origin is asymptotically stable on `D`, with local global existence and convergence
of forward trajectories. -/
theorem asympStability_of_contDiffOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D)
    (hf_lip : LocallyLipschitzOn D f) (hf0 : IsEquilibriumOrigin f)
    (hV_c1 : ContDiffOn ℝ 1 Vtilde D) (hV0 : Vtilde 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < Vtilde x)
    (hstrict : ∀ x ∈ D, x ≠ 0 → 0 < -fderiv ℝ Vtilde x (f x)) :
    IsAsympStableOrigin f D ∧
      ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
        x₀ ∈ D ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol f D x₀ x ∧
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
            EqOn y x (Ici 0) := by
  have hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (fderiv ℝ Vtilde x) x := fun x hx ↦
    ((hV_c1.differentiableOn one_ne_zero).differentiableAt
      (mem_interior_iff_mem_nhds.mp hx)).hasFDerivAt
  obtain ⟨hasymp, δ, hδ, hex⟩ := asympStability_hasFDerivAt hD hf_lip hf0 hV' hV0
    (fun x hx hne ↦ hVpos x (interior_subset hx) hne)
    (fun x hx hne ↦ hstrict x (interior_subset hx) hne)
  exact ⟨hasymp, δ, hδ, fun x₀ hx₀ ↦ ⟨interior_subset (hex x₀ hx₀).1, (hex x₀ hx₀).2⟩⟩

end LyapunovTheorems

/-! ### 4. Region-of-attraction (ROA) estimates and unit-level scaling -/

section ROAEstimates

variable {n : ℕ}

/-- Sublevel set $\{x \in \mathbb{R}^n \mid V(x) \le \gamma\}$ used to estimate the region of
attraction of the origin. -/
def roaSublevel (V : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | V x ≤ γ}

/-- Definitional equality for `roaSublevel`. -/
theorem roaSublevel_def (V : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) :
    roaSublevel V γ = {x : EuclideanSpace ℝ (Fin n) | V x ≤ γ} := rfl

/-- Membership characterization for `roaSublevel`. -/
@[simp, grind =]
theorem mem_roaSublevel_iff {V : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ roaSublevel V γ ↔ V x ≤ γ := Iff.rfl

/-- Monotonicity of `roaSublevel` in the level `γ`. -/
theorem roaSublevel_mono {V : EuclideanSpace ℝ (Fin n) → ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    roaSublevel V γ₁ ⊆ roaSublevel V γ₂ := fun _ hx ↦ le_trans hx hγ

/-- `roaSublevel V γ` is closed when `V` is continuous. -/
theorem isClosed_roaSublevel {V : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ} (hV : Continuous V) :
    IsClosed (roaSublevel V γ) :=
  isClosed_le hV continuous_const

/-- Normalized Lyapunov function $V(x) := \tilde{V}(x) / \gamma$ scaling a $\gamma$-sublevel set
to the unit sublevel set $\{x \mid V(x) \le 1\}$. -/
noncomputable def normalizedLyapunov (Vtilde : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Vtilde x / γ

/-- Definitional equality for `normalizedLyapunov`. -/
theorem normalizedLyapunov_def (Vtilde : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) :
    normalizedLyapunov Vtilde γ = fun x ↦ Vtilde x / γ := rfl

/-- Pointwise evaluation of `normalizedLyapunov`. -/
@[simp, grind =]
theorem normalizedLyapunov_apply (Vtilde : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    normalizedLyapunov Vtilde γ x = Vtilde x / γ := rfl

/-- Scaling equivalence: for $\gamma > 0$, $\tilde{V}(x) / \gamma \le 1 \iff \tilde{V}(x) \le
\gamma$. -/
theorem roaSublevel_normalizedLyapunov_one {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hγ : 0 < γ) :
    roaSublevel (normalizedLyapunov Vtilde γ) 1 = roaSublevel Vtilde γ := by
  ext x
  simp [mem_roaSublevel_iff, div_le_one hγ]

/-- Scaling a `HasFDerivAt` Lyapunov function by `γ` preserves differentiability, positive
definiteness, and strict dissipation when `0 < γ`. -/
theorem lyapunov_hypotheses_normalizedLyapunov
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hV' : ∀ x ∈ D, HasFDerivAt Vtilde (V' x) x)
    (hV0 : Vtilde 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < Vtilde x)
    (hstrict : ∀ x ∈ D, x ≠ 0 → 0 < -V' x (f x)) :
    (∀ x ∈ D, HasFDerivAt (normalizedLyapunov Vtilde γ) (γ⁻¹ • V' x) x) ∧
      normalizedLyapunov Vtilde γ 0 = 0 ∧
      (∀ x ∈ D, x ≠ 0 → 0 < normalizedLyapunov Vtilde γ x) ∧
      (∀ x ∈ D, x ≠ 0 → 0 < -(γ⁻¹ • V' x) (f x)) := by
  refine ⟨fun x hx ↦ ?_, ?_, fun x hx hne ↦ ?_, fun x hx hne ↦ ?_⟩
  · simpa only [normalizedLyapunov_def, div_eq_inv_mul] using (hV' x hx).const_mul γ⁻¹
  · simp [hV0]
  · exact div_pos (hVpos x hx hne) hγ
  · rw [smul_apply, smul_eq_mul, ← mul_neg]
    exact mul_pos (inv_pos.mpr hγ) (hstrict x hx hne)

/-- The true region of attraction of the origin in `D`: initial states `x₀ ∈ D` admitting a global
forward ODE solution in `D` converging to `0`. -/
def trueROA (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x₀ ∈ D | ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
    ODE.IsGlobalForwardODESol f D x₀ x ∧ Tendsto x atTop (𝓝 0)}

/-- Definitional equality for `trueROA`. -/
theorem trueROA_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    trueROA f D = {x₀ ∈ D | ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsGlobalForwardODESol f D x₀ x ∧ Tendsto x atTop (𝓝 0)} := rfl

/-- Membership characterization for `trueROA`. -/
@[simp, grind =]
theorem mem_trueROA_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ trueROA f D ↔ x₀ ∈ D ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsGlobalForwardODESol f D x₀ x ∧ Tendsto x atTop (𝓝 0) := Iff.rfl

private lemma stay_in_compact_sublevel_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D K : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {γ : ℝ}
    (hK_comp : IsCompact K) (hK_int : K ⊆ interior D)
    (hK_eq : K = D ∩ roaSublevel Vtilde γ)
    (hV' : ∀ z ∈ interior D, HasFDerivAt Vtilde (V' z) z)
    (hdiss : ∀ z ∈ interior D, 0 ≤ -V' z (f z))
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ K) (hx : ODE.IsGlobalForwardODESol f D x₀ x) :
    (∀ t ≥ (0 : ℝ), x t ∈ interior D ∧ x t ∈ K) ∧ AntitoneOn (Vtilde ∘ x) (Ici 0) := by
  obtain ⟨U, hU_open, hKU, hclU_int⟩ :=
    exists_open_compact_thickening hK_comp isOpen_interior hK_int
  have hx₀_le : Vtilde x₀ ≤ γ := (hK_eq ▸ hx₀).2
  have hU_mem : ∀ T ≥ (0 : ℝ), x T ∈ U := fun T hT ↦ by
    by_contra hnot
    let S : Set ℝ := {s ∈ Icc 0 T | x s ∈ Uᶜ}
    have hS_closed : IsClosed S :=
      (hx.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc hU_open.isClosed_compl
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tstar := sInf S
    have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hnot⟩ hS_bdd
    have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by
      have hx0U : x 0 ∈ U := hx.apply_zero ▸ hKU hx₀
      exact hmem.2 (h ▸ hx0U)
    have hlt_U : ∀ s ∈ Ico 0 tstar, x s ∈ U := fun s hs ↦ by_contra fun hsU ↦
      not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hsU⟩)
    have hcl_tstar : x tstar ∈ closure U := by
      have hcwa : ContinuousWithinAt x (Ico 0 tstar) tstar :=
        (hx.continuousOn tstar hmem.1.1).mono fun s hs ↦ hs.1
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      exact mem_closure_of_tendsto hcwa (eventually_nhdsWithin_of_forall hlt_U)
    have hcc_int : ∀ s ∈ Icc 0 tstar, x s ∈ interior D := fun s hs ↦
      hs.2.lt_or_eq.elim (fun hlt ↦ hclU_int (subset_closure (hlt_U s ⟨hs.1, hlt⟩)))
        fun heq ↦ heq ▸ hclU_int hcl_tstar
    have hanti_sub : AntitoneOn (Vtilde ∘ x) (Icc 0 tstar) :=
      Dynamics.antitoneOn_Icc_of_hasDerivWithinAt_nonpos
        (fun s hs ↦ ((hV' (x s) (hcc_int s hs)).continuousAt.comp_continuousWithinAt
          ((hx.continuousOn s hs.1).mono fun _ hr ↦ hr.1)))
        (fun s hs ↦ (hV' (x s) (hcc_int s (Ico_subset_Icc_self hs))).comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt_Ici hs.1))
        (fun s hs ↦ by linarith [hdiss (x s) (hcc_int s (Ico_subset_Icc_self hs))])
    have hVt : Vtilde (x tstar) ≤ γ := by
      have hle := hanti_sub (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos.le
      simp only [Function.comp_apply, hx.apply_zero] at hle
      exact hle.trans hx₀_le
    have hmem_K : x tstar ∈ K := by
      rw [hK_eq]
      exact ⟨interior_subset (hcc_int tstar ⟨hpos.le, le_rfl⟩), hVt⟩
    exact hmem.2 (hKU hmem_K)
  have hint_all : ∀ t ≥ (0 : ℝ), x t ∈ interior D := fun t ht ↦
    hclU_int (subset_closure (hU_mem t ht))
  have hanti_all : AntitoneOn (Vtilde ∘ x) (Ici 0) :=
    Dynamics.antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (fun t ht ↦ ((hV' (x t) (hint_all t ht)).continuousAt.comp_continuousWithinAt
        (hx.continuousOn t ht)))
      (fun t ht ↦ (hV' (x t) (hint_all t ht)).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht))
      (fun t ht ↦ by linarith [hdiss (x t) (hint_all t ht)])
  refine ⟨fun t ht ↦ ⟨hint_all t ht, ?_⟩, hanti_all⟩
  rw [hK_eq]
  have hle : Vtilde (x t) ≤ Vtilde x₀ := by
    simpa only [Function.comp_apply, hx.apply_zero] using hanti_all le_rfl ht ht
  exact ⟨interior_subset (hint_all t ht), hle.trans hx₀_le⟩

/-- **ROA sublevel invariance and convergence**: any compact sublevel set
`K = D ∩ roaSublevel Vtilde γ ⊆ interior D` of a strict Lyapunov function is forward invariant in
`D` and contained in `trueROA f D`; every `x₀ ∈ K` admits a unique global forward ODE solution
staying in `K` and converging to `0`. -/
theorem roaEstimate_forwardInvariant_and_subset_trueROA
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {γ : ℝ}
    (hf_lip : LocallyLipschitzOn D f) (hf0 : IsEquilibriumOrigin f)
    (hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (V' x) x)
    (hV0 : Vtilde 0 = 0) (hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x)
    (hstrict : ∀ x ∈ interior D, x ≠ 0 → 0 < -V' x (f x))
    (hK_comp : IsCompact (D ∩ roaSublevel Vtilde γ))
    (hK_int : D ∩ roaSublevel Vtilde γ ⊆ interior D) :
    ODE.IsForwardInvariantOn f D (D ∩ roaSublevel Vtilde γ) ∧
      D ∩ roaSublevel Vtilde γ ⊆ trueROA f D ∧
      ∀ x₀ ∈ D ∩ roaSublevel Vtilde γ, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        ODE.IsGlobalForwardODESol f D x₀ x ∧
        (∀ t ≥ (0 : ℝ), x t ∈ D ∩ roaSublevel Vtilde γ) ∧
        Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
          EqOn y x (Ici 0) := by
  let K := D ∩ roaSublevel Vtilde γ
  have hdiss : ∀ x ∈ interior D, 0 ≤ -V' x (f x) := fun x hx ↦ by
    by_cases h0 : x = 0
    · rw [h0, isEquilibriumOrigin_iff.mp hf0, map_zero, neg_zero]
    · exact (hstrict x hx h0).le
  have hinv : ODE.IsForwardInvariantOn f D K := fun x₀ hx₀ x hx t ht ↦
    ((stay_in_compact_sublevel_of_hasFDerivAt hK_comp hK_int rfl hV' hdiss hx₀ hx).1 t ht).2
  have hex : ∀ x₀ ∈ K, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ODE.IsGlobalForwardODESol f D x₀ x ∧ (∀ t ≥ (0 : ℝ), x t ∈ K) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol f D x₀ y →
        EqOn y x (Ici 0) := fun x₀ hx₀ ↦ by
    have hsub_x₀ : {z ∈ interior D | Vtilde z ≤ Vtilde x₀} ⊆ K := fun z hz ↦
      ⟨interior_subset hz.1, hz.2.trans hx₀.2⟩
    obtain ⟨x, hx_int, hxK, _, huniq_int⟩ :=
      ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt isOpen_interior
        (hf_lip.mono interior_subset) hK_comp hK_int (hK_int hx₀) hsub_x₀ hV'
        (fun z hz ↦ by linarith [hdiss z hz])
    have hxD : ODE.IsGlobalForwardODESol f D x₀ x := hx_int.mono_domain interior_subset
    have hanti : AntitoneOn (Vtilde ∘ x) (Ici 0) :=
      (stay_in_compact_sublevel_of_hasFDerivAt hK_comp hK_int rfl hV' hdiss hx₀ hxD).2
    have htend : Tendsto x atTop (𝓝 0) :=
      lasalle_convergence_of_hasFDerivAt hf_lip hK_comp hK_int hV' hV0 hVpos hstrict hxD hxK hanti
    exact ⟨x, hxD, hxK, tendsto_zero_iff_norm_tendsto_zero.mp htend,
      fun y hy ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hf_lip hy hxD⟩
  refine ⟨hinv, fun x₀ hx₀ ↦ ?_, hex⟩
  obtain ⟨x, hxD, _, htend, _⟩ := hex x₀ hx₀
  exact ⟨hx₀.1, x, hxD, tendsto_zero_iff_norm_tendsto_zero.mpr htend⟩

/-- **Normalized unit-sublevel ROA estimate**: when `roaSublevel Vtilde γ` (`0 < γ`) is compact
and contained in `interior D`, the normalized Lyapunov function $V(x) = \tilde{V}(x) / \gamma$ has
unit sublevel set `roaSublevel V 1 = roaSublevel Vtilde γ`, which is forward invariant and
contained in `trueROA f D`. -/
theorem roaEstimate_normalized_unit_sublevel
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hf_lip : LocallyLipschitzOn D f) (hf0 : IsEquilibriumOrigin f)
    (hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (V' x) x)
    (hV0 : Vtilde 0 = 0) (hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x)
    (hstrict : ∀ x ∈ interior D, x ≠ 0 → 0 < -V' x (f x))
    (hcomp : IsCompact (roaSublevel Vtilde γ))
    (hint : roaSublevel Vtilde γ ⊆ interior D) :
    roaSublevel (normalizedLyapunov Vtilde γ) 1 = roaSublevel Vtilde γ ∧
      ODE.IsForwardInvariantOn f D (roaSublevel (normalizedLyapunov Vtilde γ) 1) ∧
      roaSublevel (normalizedLyapunov Vtilde γ) 1 ⊆ trueROA f D := by
  have heq_set : D ∩ roaSublevel Vtilde γ = roaSublevel Vtilde γ :=
    inter_eq_right.mpr (hint.trans interior_subset)
  have hcomp' : IsCompact (D ∩ roaSublevel Vtilde γ) := by rwa [heq_set]
  have hint' : D ∩ roaSublevel Vtilde γ ⊆ interior D := by rwa [heq_set]
  have hroa := roaEstimate_forwardInvariant_and_subset_trueROA hf_lip hf0 hV' hV0 hVpos hstrict
    hcomp' hint'
  rw [roaSublevel_normalizedLyapunov_one hγ]
  exact ⟨rfl, heq_set ▸ hroa.1, heq_set ▸ hroa.2.1⟩

/-- **$C^1$ ROA sublevel estimate**: specialization of
`roaEstimate_forwardInvariant_and_subset_trueROA` to `ContDiffOn ℝ 1 Vtilde D`. -/
theorem roaEstimate_of_contDiffOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Vtilde : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hf_lip : LocallyLipschitzOn D f) (hf0 : IsEquilibriumOrigin f)
    (hV_c1 : ContDiffOn ℝ 1 Vtilde D) (hV0 : Vtilde 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < Vtilde x)
    (hstrict : ∀ x ∈ D, x ≠ 0 → 0 < -fderiv ℝ Vtilde x (f x))
    (hK_comp : IsCompact (D ∩ roaSublevel Vtilde γ))
    (hK_int : D ∩ roaSublevel Vtilde γ ⊆ interior D) :
    ODE.IsForwardInvariantOn f D (D ∩ roaSublevel Vtilde γ) ∧
      D ∩ roaSublevel Vtilde γ ⊆ trueROA f D := by
  have hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (fderiv ℝ Vtilde x) x := fun x hx ↦
    ((hV_c1.differentiableOn one_ne_zero).differentiableAt
      (mem_interior_iff_mem_nhds.mp hx)).hasFDerivAt
  have hroa := roaEstimate_forwardInvariant_and_subset_trueROA hf_lip hf0 hV' hV0
    (fun x hx hne ↦ hVpos x (interior_subset hx) hne)
    (fun x hx hne ↦ hstrict x (interior_subset hx) hne) hK_comp hK_int
  exact ⟨hroa.1, hroa.2.1⟩

end ROAEstimates

/-! ### 5. Sum-of-squares polynomials, quadratic modules, and Putinar's Positivstellensatz -/

section SOSAndPutinar

variable {n m : ℕ}

/-- A multivariate polynomial $p \in \mathcal{R}_n$ is sum-of-squares (SOS) if `IsSumSq p`. -/
def IsSOSPoly (p : MvPolynomial (Fin n) ℝ) : Prop :=
  IsSumSq p

/-- Definitional equality for `IsSOSPoly`. -/
theorem isSOSPoly_def (p : MvPolynomial (Fin n) ℝ) :
    IsSOSPoly p = IsSumSq p := rfl

/-- Characterization of `IsSOSPoly`. -/
@[simp, grind =]
theorem isSOSPoly_iff {p : MvPolynomial (Fin n) ℝ} :
    IsSOSPoly p ↔ IsSumSq p := Iff.rfl

/-- Explicit finite-sum-of-squares representation: `IsSOSPoly p` if and only if there exist
`r : ℕ` and polynomials `h : Fin r → MvPolynomial (Fin n) ℝ` with $p = \sum_{i=1}^r h_i^2$. -/
theorem isSOSPoly_iff_exists_sum_sq {p : MvPolynomial (Fin n) ℝ} :
    IsSOSPoly p ↔ ∃ (r : ℕ) (h : Fin r → MvPolynomial (Fin n) ℝ), p = ∑ i : Fin r, h i ^ 2 := by
  rw [isSOSPoly_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨_, h, hp⟩ ↦ hp ▸ IsSumSq.sum_sq Finset.univ h⟩
  induction hp with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add a b _ ih =>
    obtain ⟨r, h, rfl⟩ := ih
    refine ⟨r + 1, Fin.cons a h, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, sq]
    simp

/-- The cone $\Sigma_n$ of all SOS polynomials in `n` real variables. -/
def sosSet (n : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  {p | IsSOSPoly p}

/-- Definitional equality for `sosSet`. -/
theorem sosSet_def (n : ℕ) : sosSet n = {p | IsSOSPoly p} := rfl

/-- Membership characterization for `sosSet`. -/
@[simp, grind =]
theorem mem_sosSet_iff {p : MvPolynomial (Fin n) ℝ} :
    p ∈ sosSet n ↔ IsSOSPoly p := Iff.rfl

/-- Every SOS polynomial evaluates nonnegatively everywhere on $\mathbb{R}^n$. -/
theorem eval_nonneg_of_isSOSPoly {p : MvPolynomial (Fin n) ℝ} (hp : IsSOSPoly p) (x : Fin n → ℝ) :
    0 ≤ MvPolynomial.eval x p :=
  MvPolynomial.isSumSq_eval_nonneg (isSOSPoly_iff.mp hp) x

/-- Finitely generated quadratic module $\mathcal{M}(g_1, \dots, g_m)$ generated by `g`. -/
noncomputable def quadraticModuleFin (g : Fin m → MvPolynomial (Fin n) ℝ) :
    AddSubmonoid (MvPolynomial (Fin n) ℝ) :=
  AddSubmonoid.quadraticModuleClosure (Set.range g)

/-- Definitional equality for `quadraticModuleFin`. -/
theorem quadraticModuleFin_def (g : Fin m → MvPolynomial (Fin n) ℝ) :
    quadraticModuleFin g = AddSubmonoid.quadraticModuleClosure (Set.range g) := rfl

/-- Explicit membership characterization of $\mathcal{M}(g_1, \dots, g_m)$:
`p ∈ quadraticModuleFin g` iff $p = \sigma_0 + \sum_j \sigma_j g_j$ with $\sigma_0, \sigma_j$
sum-of-squares polynomials. -/
theorem mem_quadraticModuleFin_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} :
    p ∈ quadraticModuleFin g ↔
      ∃ (s₀ : MvPolynomial (Fin n) ℝ) (s : Fin m → MvPolynomial (Fin n) ℝ),
        IsSOSPoly s₀ ∧ (∀ j, IsSOSPoly (s j)) ∧ p = s₀ + ∑ j : Fin m, s j * g j := by
  rw [quadraticModuleFin_def, AddSubmonoid.mem_quadraticModuleClosure_range_iff]
  rfl

/-- Every polynomial in `quadraticModuleFin g` is nonnegative on the basic closed semialgebraic
set $\{x \mid \forall j, g_j(x) \ge 0\}$. -/
theorem eval_nonneg_of_mem_quadraticModuleFin {g : Fin m → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ quadraticModuleFin g) {x : Fin n → ℝ}
    (hx : x ∈ MvPolynomial.basicClosedSet (Set.range g)) :
    0 ≤ MvPolynomial.eval x p := by
  rw [quadraticModuleFin_def] at hp
  rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure (Set.range g)] at hx
  exact hx p hp

private lemma basicClosedSet_singleton_eq_ge_zero (u : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.basicClosedSet ({u} : Set (MvPolynomial (Fin n) ℝ)) =
      {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x u} := by
  ext x
  simp

/-- Compactness of `{x | ∀ j, 0 ≤ eval x (g j)}` follows from a compact-locus certificate
`u ∈ quadraticModuleFin g`. -/
theorem isCompact_basicClosedSet_of_mem_quadraticModuleFin
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : MvPolynomial (Fin n) ℝ}
    (hu : u ∈ quadraticModuleFin g)
    (hu_comp : IsCompact {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x u}) :
    IsCompact (MvPolynomial.basicClosedSet (Set.range g)) :=
  MvPolynomial.isCompact_basicClosedSet_of_compact_certificate
    (quadraticModuleFin_def g ▸ hu) (basicClosedSet_singleton_eq_ge_zero u ▸ hu_comp)

/-- **Putinar's Positivstellensatz (compact-certificate form)**: if `u ∈ quadraticModuleFin g` has
compact nonnegativity locus $\{x \mid u(x) \ge 0\}$, then every polynomial `p` strictly positive
on $\{x \mid \forall j, g_j(x) \ge 0\}$ belongs to `quadraticModuleFin g`. -/
theorem putinarPositivstellensatz_compact_certificate
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : MvPolynomial (Fin n) ℝ}
    (hu : u ∈ quadraticModuleFin g)
    (hu_comp : IsCompact {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x u})
    {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ x ∈ MvPolynomial.basicClosedSet (Set.range g), 0 < MvPolynomial.eval x p) :
    p ∈ quadraticModuleFin g :=
  MvPolynomial.mem_quadraticModuleClosure_of_compact_certificate
    (quadraticModuleFin_def g ▸ hu) (basicClosedSet_singleton_eq_ge_zero u ▸ hu_comp) hp

/-- **Putinar SOS representation**: under the hypotheses of
`putinarPositivstellensatz_compact_certificate`, `p` admits an explicit representation
$p = \sigma_0 + \sum_j \sigma_j g_j$ with $\sigma_0, \sigma_j \in \Sigma_n$. -/
theorem putinar_exists_sos_repr
    {g : Fin m → MvPolynomial (Fin n) ℝ} {u : MvPolynomial (Fin n) ℝ}
    (hu : u ∈ quadraticModuleFin g)
    (hu_comp : IsCompact {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x u})
    {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ x ∈ MvPolynomial.basicClosedSet (Set.range g), 0 < MvPolynomial.eval x p) :
    ∃ (s₀ : MvPolynomial (Fin n) ℝ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      IsSOSPoly s₀ ∧ (∀ j, IsSOSPoly (s j)) ∧ p = s₀ + ∑ j : Fin m, s j * g j :=
  (mem_quadraticModuleFin_iff).mp
    (putinarPositivstellensatz_compact_certificate hu hu_comp hp)

/-- **Polynomial Lyapunov soundness**: if `f` has equilibrium `0`, `V(0) = 0`, `φ₁, φ₂` are
positive definite on `D` (`0 ∈ interior D`), and `V - φ₁ ≥ 0` and `-polyLieDeriv V f - φ₂ ≥ 0` on
`D`, then `0` is asymptotically stable on `D` for `polyFieldEval f`. -/
theorem asympStability_of_poly_lyapunov
    {f : Fin n → MvPolynomial (Fin n) ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {V φ₁ φ₂ : MvPolynomial (Fin n) ℝ}
    (hD : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D)
    (hf0 : IsEquilibriumOrigin (polyFieldEval f))
    (hV0 : MvPolynomial.eval (0 : Fin n → ℝ) V = 0)
    (hφ₁ : ∀ x ∈ D, x ≠ 0 → 0 < MvPolynomial.eval x φ₁)
    (hφ₂ : ∀ x ∈ D, x ≠ 0 → 0 < MvPolynomial.eval x φ₂)
    (hV_ge : ∀ x ∈ D, 0 ≤ MvPolynomial.eval x (V - φ₁))
    (hdV_ge : ∀ x ∈ D, 0 ≤ MvPolynomial.eval x (-polyLieDeriv V f - φ₂)) :
    IsAsympStableOrigin (polyFieldEval f) D ∧
      ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
        x₀ ∈ interior D ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol (polyFieldEval f) D x₀ x ∧
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
            ODE.IsGlobalForwardODESol (polyFieldEval f) D x₀ y → EqOn y x (Ici 0) := by
  let Vtilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ MvPolynomial.eval x V
  let V' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j V) •
      EuclideanSpace.proj (𝕜 := ℝ) j
  have hV' : ∀ x ∈ interior D, HasFDerivAt Vtilde (V' x) x := fun x _ ↦
    hasFDerivAt_eval_euclidean V x
  have hV0' : Vtilde 0 = 0 := by simpa [Vtilde] using hV0
  have hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x := fun x hx hne ↦ by
    have hD_mem := interior_subset hx
    have h1 := hφ₁ x hD_mem hne
    have h2 := hV_ge x hD_mem
    simp only [map_sub] at h2
    change 0 < MvPolynomial.eval x V
    linarith
  have hstrict : ∀ x ∈ interior D, x ≠ 0 → 0 < -V' x (polyFieldEval f x) := fun x hx hne ↦ by
    have hD_mem := interior_subset hx
    have h1 := hφ₂ x hD_mem hne
    have h2 := hdV_ge x hD_mem
    simp only [map_sub, map_neg] at h2
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y V) x = V' x :=
      (hasFDerivAt_eval_euclidean V x).fderiv
    have hlie : V' x (polyFieldEval f x) = MvPolynomial.eval x (polyLieDeriv V f) := by
      rw [← hfd, eval_polyLieDeriv_eq_fderiv]
    rw [hlie]
    linarith
  exact asympStability_hasFDerivAt hD (locallyLipschitzOn_polyFieldEval f D) hf0 hV' hV0'
    hVpos hstrict

/-- **SOS / quadratic-module Lyapunov soundness**: if `D` (`0 ∈ interior D`) lies in the
semialgebraic locus cut out by `g`, `V - φ₁ ∈ quadraticModuleFin g`, and
`-polyLieDeriv V f - φ₂ ∈ quadraticModuleFin g` with `φ₁, φ₂` positive definite on `D` and
`V(0) = 0`, then `0` is asymptotically stable on `D` for `polyFieldEval f`. -/
theorem asympStability_of_quadraticModuleFin_lyapunov
    {f : Fin n → MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V φ₁ φ₂ : MvPolynomial (Fin n) ℝ}
    (hD : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D)
    (hDg : ∀ x ∈ D, (x : Fin n → ℝ) ∈ MvPolynomial.basicClosedSet (Set.range g))
    (hf0 : IsEquilibriumOrigin (polyFieldEval f))
    (hV0 : MvPolynomial.eval (0 : Fin n → ℝ) V = 0)
    (hφ₁ : ∀ x ∈ D, x ≠ 0 → 0 < MvPolynomial.eval x φ₁)
    (hφ₂ : ∀ x ∈ D, x ≠ 0 → 0 < MvPolynomial.eval x φ₂)
    (hV_qm : V - φ₁ ∈ quadraticModuleFin g)
    (hdV_qm : -polyLieDeriv V f - φ₂ ∈ quadraticModuleFin g) :
    IsAsympStableOrigin (polyFieldEval f) D ∧
      ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
        x₀ ∈ interior D ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol (polyFieldEval f) D x₀ x ∧
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
            ODE.IsGlobalForwardODESol (polyFieldEval f) D x₀ y → EqOn y x (Ici 0) :=
  asympStability_of_poly_lyapunov hD hf0 hV0 hφ₁ hφ₂
    (fun x hx ↦ eval_nonneg_of_mem_quadraticModuleFin hV_qm (hDg x hx))
    (fun x hx ↦ eval_nonneg_of_mem_quadraticModuleFin hdV_qm (hDg x hx))

/-- **Sublevel-domain SOS Lyapunov soundness**: on `D = polySublevelLt p β` (`{x | p(x) < β}` with
`p(0) < β`), quadratic-module membership in `quadraticModuleFin ![MvPolynomial.C β - p]` certifies
asymptotic stability of the origin for `polyFieldEval f`. -/
theorem asympStability_of_polySublevelLt_sos
    {f : Fin n → MvPolynomial (Fin n) ℝ} {p V φ₁ φ₂ : MvPolynomial (Fin n) ℝ} {β : ℝ}
    (hp0 : MvPolynomial.eval (0 : Fin n → ℝ) p < β)
    (hf0 : IsEquilibriumOrigin (polyFieldEval f))
    (hV0 : MvPolynomial.eval (0 : Fin n → ℝ) V = 0)
    (hφ₁ : ∀ x ∈ polySublevelLt p β, x ≠ 0 → 0 < MvPolynomial.eval x φ₁)
    (hφ₂ : ∀ x ∈ polySublevelLt p β, x ≠ 0 → 0 < MvPolynomial.eval x φ₂)
    (hV_qm : V - φ₁ ∈ quadraticModuleFin ![MvPolynomial.C β - p])
    (hdV_qm : -polyLieDeriv V f - φ₂ ∈ quadraticModuleFin ![MvPolynomial.C β - p]) :
    IsAsympStableOrigin (polyFieldEval f) (polySublevelLt p β) ∧
      ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
        x₀ ∈ polySublevelLt p β ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          ODE.IsGlobalForwardODESol (polyFieldEval f) (polySublevelLt p β) x₀ x ∧
          Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
          ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
            ODE.IsGlobalForwardODESol (polyFieldEval f) (polySublevelLt p β) x₀ y →
              EqOn y x (Ici 0) := by
  have hDg : ∀ x ∈ polySublevelLt p β,
      (x : Fin n → ℝ) ∈ MvPolynomial.basicClosedSet (Set.range ![MvPolynomial.C β - p]) := by
    intro x hx
    rw [MvPolynomial.mem_basicClosedSet_iff]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    change 0 ≤ MvPolynomial.eval x (MvPolynomial.C β - p)
    simp only [map_sub, MvPolynomial.eval_C]
    exact sub_nonneg.mpr (mem_polySublevelLt_iff.mp hx).le
  obtain ⟨hasymp, δ, hδ, hex⟩ := asympStability_of_quadraticModuleFin_lyapunov
    (zero_mem_interior_polySublevelLt hp0) hDg hf0 hV0 hφ₁ hφ₂ hV_qm hdV_qm
  exact ⟨hasymp, δ, hδ, fun x₀ hx₀ ↦ ⟨interior_subset (hex x₀ hx₀).1, (hex x₀ hx₀).2⟩⟩

end SOSAndPutinar

/-! ### 6. Active polynomial SOS Lyapunov and ROA benchmark witness -/

section Witnesses

/-- **Active planar SOS Lyapunov and ROA witness**: on `EuclideanSpace ℝ (Fin 2)`, the linear
damped polynomial system $\dot{x} = -x$ with Lyapunov polynomial $V(x) = x_0^2 + x_1^2$ satisfies
exact SOS feasibility on the unit disk $D = \{x \mid V(x) < 1\}$, yielding asymptotic stability of
the origin and forward invariance / convergence on `roaSublevel (eval · V) (1 / 2) ⊆ trueROA`. -/
theorem planarLinearDecay_sos_witness :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![-MvPolynomial.X 0, -MvPolynomial.X 1]
    let V : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    let D := polySublevelLt V 1
    IsEquilibriumOrigin (polyFieldEval f) ∧
      IsAsympStableOrigin (polyFieldEval f) D ∧
      ODE.IsForwardInvariantOn (polyFieldEval f) D
        (roaSublevel (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x V) (1 / 2)) ∧
      roaSublevel (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x V) (1 / 2) ⊆
        trueROA (polyFieldEval f) D := by
  intro f V D
  have hV_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval x V = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    simp [V]
  have hV_pos : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < MvPolynomial.eval x V :=
    fun x hne ↦ by
      rw [hV_eval]
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hne
      ext i
      fin_cases i <;> simp [hx0, hx1]
  have hf0 : IsEquilibriumOrigin (polyFieldEval f) := by
    rw [isEquilibriumOrigin_iff]
    ext i
    fin_cases i <;> simp [f]
  have hV0 : MvPolynomial.eval (0 : Fin 2 → ℝ) V = 0 := by simp [V]
  have hlie_eq : -polyLieDeriv V f = 2 * V := by
    rw [polyLieDeriv_def, Fin.sum_univ_two]
    simp only [V, f, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X]
    norm_num
    ring
  have hV_qm : V - V ∈ quadraticModuleFin ![MvPolynomial.C 1 - V] := by
    rw [sub_self]
    exact (quadraticModuleFin _).zero_mem
  have hdV_qm : -polyLieDeriv V f - 2 * V ∈ quadraticModuleFin ![MvPolynomial.C 1 - V] := by
    rw [hlie_eq, sub_self]
    exact (quadraticModuleFin _).zero_mem
  have hφ₂ : ∀ x ∈ D, x ≠ 0 → 0 < MvPolynomial.eval x (2 * V) := fun x _ hne ↦ by
    rw [map_mul, MvPolynomial.eval_ofNat]
    exact mul_pos zero_lt_two (hV_pos x hne)
  have hasymp := (asympStability_of_polySublevelLt_sos (p := V) (φ₁ := V) (φ₂ := 2 * V) (β := 1)
    (by simp [V]) hf0 hV0 (fun x _ hne ↦ hV_pos x hne) hφ₂ hV_qm hdV_qm).1
  let Vtilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ MvPolynomial.eval x V
  let V' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun x ↦ ∑ j : Fin 2, MvPolynomial.eval x (MvPolynomial.pderiv j V) •
      EuclideanSpace.proj (𝕜 := ℝ) j
  have hcomp_roa : IsCompact (roaSublevel Vtilde (1 / 2)) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_roaSublevel (continuous_eval_euclidean V)) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    rw [mem_roaSublevel_iff] at hx
    have hx_eval : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 2 := hV_eval x ▸ hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith
  have hint_roa : roaSublevel Vtilde (1 / 2) ⊆ interior D := by
    rw [(isOpen_polySublevelLt V 1).interior_eq]
    intro x hx
    rw [mem_roaSublevel_iff] at hx
    change MvPolynomial.eval x V < 1
    linarith
  have hsub_eq : D ∩ roaSublevel Vtilde (1 / 2) = roaSublevel Vtilde (1 / 2) :=
    inter_eq_right.mpr (hint_roa.trans interior_subset)
  have hcomp' : IsCompact (D ∩ roaSublevel Vtilde (1 / 2)) := by rwa [hsub_eq]
  have hint' : D ∩ roaSublevel Vtilde (1 / 2) ⊆ interior D := by rwa [hsub_eq]
  have hroa := roaEstimate_forwardInvariant_and_subset_trueROA
    (locallyLipschitzOn_polyFieldEval f D) hf0
    (fun x _ ↦ hasFDerivAt_eval_euclidean V x) hV0 (fun x _ hne ↦ hV_pos x hne)
    (fun x _ hne ↦ by
      have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y V) x = V' x :=
        (hasFDerivAt_eval_euclidean V x).fderiv
      have hlie : V' x (polyFieldEval f x) = MvPolynomial.eval x (polyLieDeriv V f) := by
        rw [← hfd, eval_polyLieDeriv_eq_fderiv]
      rw [hlie]
      have hneg : -MvPolynomial.eval x (polyLieDeriv V f) = 2 * MvPolynomial.eval x V := by
        rw [← map_neg, hlie_eq, map_mul]; norm_num
      rw [hneg]
      exact mul_pos zero_lt_two (hV_pos x hne))
    hcomp' hint'
  rw [hsub_eq] at hroa
  exact ⟨hf0, hasymp, hroa.1, hroa.2.1⟩

end Witnesses

end Papers.arxiv_1501_05266
