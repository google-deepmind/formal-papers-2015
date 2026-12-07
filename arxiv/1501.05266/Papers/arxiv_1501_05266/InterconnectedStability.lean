module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "A
   Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector
   Lyapunov Functions", arXiv:1501.05266v2, https://arxiv.org/abs/1501.05266v2. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Multivariate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.Control.Passivity.LocalLaSalle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Interconnected Systems, Vector Lyapunov Stability, and SOS Reduction

Formalizes interconnected polynomial system decomposition, initial subsystem Lyapunov
certification, asymptotic stability equivalence, vector Lyapunov stability, SOS reduction via
Putinar's Positivstellensatz, and iterative persistence (`arXiv:1501.05266v2`, `acc_v7.tex`,
Sections III–IV and Appendix A) under standard Lean axioms.

## Main declarations
* **Decomposition**: `subsysProj`, `assembleState`, `fullInterconnectedField`, `subsysLieDeriv`,
  `fullInterconnectedEval`, `neighborSet`, `HasNeighborScope`.
* **Initial Lyapunov**: `IsSubsysPosDefOn`, `IsSubsysInitLyapunovSOS`,
  `isLocalAsympStable_of_isSubsysInitLyapunovSOS`, `tendsto_zero_iff_forall_tendsto_lyap`.
* **Vector Lyapunov**: `annularDomain`, `sublevelDomain`, `IsInterconnectedAsympStableIn`,
  `interconnected_bounded_and_converge_to_limit_sublevel`,
  `interconnected_asympStable_of_annular_neg`, `exists_forwardSol_in_sublevelDomain`.
* **Local SOS**: `LocalVars`, `localSubsysLieDeriv`, `condAsymptoticSOS`,
  `condAsymptoticSOSWithMargin`, `condAsymptoticSOSWithMargin_iff_of_isArchimedean`,
  `condAsymptoticSOS_step_feasible`, `exists_forall_condAsymptoticSOS_of_zero`.
* **Sharpness witnesses**: `not_strict_neg_of_condAsymptoticSOS_witness`,
  `erratum1_noncompact_polynomial_counterexample`, `erratum3_pos_limit_not_lyapunov_stable_witness`.

## Source correspondence & Formalization Notes
Corresponds to `acc_v7.tex`, Sections III, IV, and IV-A (Eqs.
(9a)–(17b), Lemma 1, Footnotes 5–6) and Appendix A (lines 643–678). Lemma 1 and Eq. (12) require
compact `{x_i | V_i ≤ ε_i^0}` (`erratum1_noncompact_polynomial_counterexample`); Eq. (16)
requires a positive margin (`not_strict_neg_of_condAsymptoticSOS_witness`); Lemma 1, Footnote 5
(`lim ε_i^k = L_i > 0`, line 330) yields convergence to `{∀ i, V_i ≤ L_i}`, not origin Lyapunov
stability (`erratum3_pos_limit_not_lyapunov_stable_witness`).
-/

@[expose] public section

open AddSubmonoid (quadraticModuleClosure)
open Filter Metric Set Topology
open MvPolynomial (C X eval pderiv rename basicClosedSet)
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_1501_05266

/-! ### 1. Interconnected Polynomial Dynamical System Decomposition -/
section Decomposition
section
variable {m : ℕ} (n : Fin m → ℕ)
/-- Projection from the full interconnected Euclidean state space onto subsystem `i`. -/
def subsysProj (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    EuclideanSpace ℝ (Fin (n i)) := WithLp.toLp 2 (fun k ↦ x ⟨i, k⟩)
/-- Definitional formula for `subsysProj`. -/
theorem subsysProj_def (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    subsysProj n i x = WithLp.toLp 2 (fun k ↦ x ⟨i, k⟩) := rfl
/-- Coordinatewise evaluation of `subsysProj`. -/
@[simp, grind =] theorem subsysProj_apply (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j)))
    (k : Fin (n i)) : subsysProj n i x k = x ⟨i, k⟩ := rfl
/-- `subsysProj` vanishes at `0`. -/
@[simp] theorem subsysProj_zero (i : Fin m) : subsysProj n i 0 = 0 := by ext k; simp
/-- `subsysProj` preserves addition. -/
@[simp] theorem subsysProj_add (i : Fin m) (x y : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    subsysProj n i (x + y) = subsysProj n i x + subsysProj n i y := by ext k; simp
/-- `subsysProj` preserves scalar multiplication. -/
@[simp] theorem subsysProj_smul (i : Fin m) (c : ℝ) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    subsysProj n i (c • x) = c • subsysProj n i x := by ext k; simp
/-- Squared Euclidean norm decomposes orthogonally across subsystem projections. -/
theorem norm_sq_eq_sum_subsysProj (x : EuclideanSpace ℝ (Σ j, Fin (n j))) : ‖x‖ ^ 2 =
    ∑ i, ‖subsysProj n i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.norm_sq_eq_of_L2]; rfl
/-- Subsystem projections contract norms: `‖subsysProj n i x‖ ≤ ‖x‖`. -/
theorem norm_subsysProj_le (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    ‖subsysProj n i x‖ ≤ ‖x‖ := le_of_sq_le_sq (by
  rw [norm_sq_eq_sum_subsysProj]; exact Finset.single_le_sum
    (fun j _ ↦ sq_nonneg (‖subsysProj n j x‖)) (Finset.mem_univ i)) (norm_nonneg x)
/-- Continuous linear map realizing `subsysProj n i`. -/
noncomputable def subsysProjCLM (i : Fin m) :
    EuclideanSpace ℝ (Σ j, Fin (n j)) →L[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
  LinearMap.mkContinuous
    { toFun := subsysProj n i, map_add' := subsysProj_add n i, map_smul' := subsysProj_smul n i }
    1 (fun x ↦ by simpa using norm_subsysProj_le n i x)
/-- Evaluation of `subsysProjCLM` agrees with `subsysProj`. -/
@[simp, grind =] theorem subsysProjCLM_apply (i : Fin m)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) : subsysProjCLM n i x = subsysProj n i x := rfl
/-- `subsysProj n i` is continuous. -/
theorem continuous_subsysProj (i : Fin m) : Continuous (subsysProj n i) :=
  (subsysProjCLM n i).continuous
/-- Fréchet derivative of `subsysProj n i` at any point. -/
theorem hasFDerivAt_subsysProj (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    HasFDerivAt (subsysProj n i) (subsysProjCLM n i) x := (subsysProjCLM n i).hasFDerivAt
/-- Reassembly map combining subsystem states into the full interconnected state space. -/
def assembleState (y : ∀ i, EuclideanSpace ℝ (Fin (n i))) :
    EuclideanSpace ℝ (Σ j, Fin (n j)) := WithLp.toLp 2 (fun p ↦ y p.1 p.2)
/-- Definitional formula for `assembleState`. -/
theorem assembleState_def (y : ∀ i, EuclideanSpace ℝ (Fin (n i))) :
    assembleState n y = WithLp.toLp 2 (fun p ↦ y p.1 p.2) := rfl
/-- Coordinatewise evaluation of `assembleState`. -/
@[simp, grind =] theorem assembleState_apply (y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (p : Σ j, Fin (n j)) : assembleState n y p = y p.1 p.2 := rfl
/-- Projecting `assembleState n y` onto subsystem `i` recovers `y i`. -/
@[simp] theorem subsysProj_assembleState (y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (i : Fin m) :
    subsysProj n i (assembleState n y) = y i := by ext k; simp
/-- Reassembling the subsystem projections of `x` recovers `x`. -/
@[simp] theorem assembleState_subsysProj (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    assembleState n (fun i ↦ subsysProj n i x) = x := by ext p; simp
/-- `assembleState` is continuous on the product of subsystem spaces. -/
theorem continuous_assembleState : Continuous (assembleState n) :=
  (EuclideanSpace.equiv (Σ j, Fin (n j)) ℝ).symm.continuous.comp (continuous_pi fun p ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (n p.1) ↦ ℝ) p.2).comp (continuous_apply p.1))
/-- A vector vanishes iff all of its subsystem projections vanish. -/
theorem eq_zero_iff_forall_subsysProj (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    x = 0 ↔ ∀ i, subsysProj n i x = 0 := ⟨fun h i ↦ by rw [h, subsysProj_zero], fun h ↦ by
  ext p; simpa [subsysProj_apply] using congrArg (fun z : EuclideanSpace ℝ _ ↦ z p.2) (h p.1)⟩
/-- Product compactness of subsystem sets pulled back to the full interconnected state space. -/
theorem isCompact_setOf_forall_subsysProj (K : ∀ i, Set (EuclideanSpace ℝ (Fin (n i))))
    (hK : ∀ i, IsCompact (K i)) :
    IsCompact {x : EuclideanSpace ℝ (Σ j, Fin (n j)) | ∀ i, subsysProj n i x ∈ K i} := by
  rw [show {x : EuclideanSpace ℝ (Σ j, Fin (n j)) | ∀ i, subsysProj n i x ∈ K i} = assembleState n
    '' pi univ K by ext x; exact ⟨fun hx ↦ ⟨fun i ↦ subsysProj n i x, fun i _ ↦ hx i,
      assembleState_subsysProj n x⟩, fun ⟨y, hy, hyx⟩ i ↦ by rw [← hyx]; simpa using hy i trivial⟩]
  exact (isCompact_univ_pi hK).image (continuous_assembleState n)
end
private lemma hasFDerivAt_mvPolynomial_eval_euclidean {σ : Type*} [Finite σ] (p : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) : HasFDerivAt (fun y : EuclideanSpace ℝ σ ↦ eval y p) (fderiv ℝ (fun y
    : EuclideanSpace ℝ σ ↦ eval y p) x) x :=
  let _ := Fintype.ofFinite σ
  ((p.hasFDerivAt_eval (EuclideanSpace.equiv σ ℝ x)).comp x
    (EuclideanSpace.equiv σ ℝ).hasFDerivAt).differentiableAt.hasFDerivAt
private lemma eval_eq_of_eq_on_vars {σ : Type*} (p : MvPolynomial σ ℝ) {x y : σ → ℝ}
    (hxy : ∀ v ∈ p.vars, x v = y v) : eval x p = eval y p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; exact Finset.sum_congr rfl fun d hd ↦
    congrArg _ (Finset.prod_congr rfl fun v hv ↦ by
      rw [hxy v (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hv⟩)])
private lemma eval_zeroOutVar {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ) (v : σ)
    (x : σ → ℝ) : eval x (MvPolynomial.eval₂ C (fun u ↦ if u = v then 0 else X u) p) =
      eval (Function.update x v 0) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp | add a b iha ihb => simp [MvPolynomial.eval₂_add, iha, ihb]
  | mul_X a u iha =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, iha]
    by_cases huv : u = v <;> simp [huv]
private lemma notMem_vars_zeroOutVar {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ) (v : σ) :
    v ∉ (MvPolynomial.eval₂ C (fun u ↦ if u = v then 0 else X u) p).vars := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.vars_C]
  | add a b iha ihb =>
    rw [MvPolynomial.eval₂_add]
    exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h)).elim iha ihb
  | mul_X a u iha =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; by_cases huv : u = v; · simp [huv]
    · simp only [huv, ↓reduceIte]; exact fun h ↦ (Finset.mem_union.mp
        (MvPolynomial.vars_mul _ _ h)).elim iha fun hx ↦
          huv (Finset.mem_singleton.mp (by rwa [MvPolynomial.vars_X] at hx)).symm
private lemma mem_vars_iff_exists_eval_ne {σ : Type*} (p : MvPolynomial σ ℝ) (v : σ) :
    v ∈ p.vars ↔ ∃ x x' : σ → ℝ, (∀ u ≠ v, x u = x' u) ∧ eval x p ≠ eval x' p := by
  classical
  refine ⟨fun hv ↦ ?_, fun ⟨x, x', hagree, hne⟩ ↦ by
    by_contra hv; exact hne (eval_eq_of_eq_on_vars p fun u hu ↦ hagree u fun h ↦ hv (h ▸ hu))⟩
  by_contra! hconst; have hqp : MvPolynomial.eval₂ C (fun u ↦ if u = v then 0 else X u) p = p :=
    MvPolynomial.funext fun x ↦ (eval_zeroOutVar p v x).trans
      (hconst _ x fun u hu ↦ Function.update_of_ne hu 0 x)
  have hvq := notMem_vars_zeroOutVar p v; rw [hqp] at hvq; exact hvq hv
section
variable {m : ℕ} {n : Fin m → ℕ}
/-- Convergence to `0` in the interconnected state space iff each subsystem converges to `0`. -/
theorem tendsto_total_zero_iff_forall_subsysProj {α : Type*} {l : Filter α}
    (x : α → EuclideanSpace ℝ (Σ j, Fin (n j))) :
    Tendsto x l (𝓝 0) ↔ ∀ i, Tendsto (fun t ↦ subsysProj n i (x t)) l (𝓝 0) := by
  refine ⟨fun hx i ↦ by simpa only [subsysProj_zero, Function.comp_def] using
      ((continuous_subsysProj n i).tendsto 0).comp hx, fun h ↦ ?_⟩
  refine ((continuous_assembleState n).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)).congr'
    (Eventually.of_forall fun t ↦ assembleState_subsysProj n (x t)) |>.trans ?_
  rw [show assembleState n (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (n _)))) = 0 by ext p; simp]
section
variable (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
  (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
  (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
/-- Full interconnected polynomial vector field combining lifted `f` and `g`. -/
noncomputable def fullInterconnectedField : (Σ j, Fin (n j)) → MvPolynomial (Σ j, Fin (n j)) ℝ :=
  fun ⟨i, k⟩ ↦ rename (Sigma.mk i) (f i k) + g i k
/-- Definitional formula for `fullInterconnectedField`. -/
theorem fullInterconnectedField_def :
    fullInterconnectedField f g = fun ⟨i, k⟩ ↦ rename (Sigma.mk i) (f i k) + g i k := rfl
/-- Componentwise evaluation of `fullInterconnectedField`. -/
@[simp, grind =] theorem fullInterconnectedField_apply (i : Fin m) (k : Fin (n i)) :
    fullInterconnectedField f g ⟨i, k⟩ = rename (Sigma.mk i) (f i k) + g i k := rfl
/-- Evaluation of subsystem polynomial `V i` on `subsysProj n i x`. -/
noncomputable def subsysEval (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) : ℝ :=
  eval (subsysProj n i x) (V i)
/-- Definitional formula for `subsysEval`. -/
theorem subsysEval_def (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    subsysEval V i x = eval (subsysProj n i x) (V i) := rfl
/-- `subsysEval` equals global evaluation of the renamed subsystem polynomial. -/
@[simp, grind =] theorem subsysEval_apply (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    subsysEval V i x = eval x (rename (Sigma.mk i) (V i)) := by
  rw [subsysEval_def, MvPolynomial.eval_rename]; rfl
/-- Evaluation of the isolated subsystem polynomial vector field `f i`. -/
noncomputable def subsysFieldEval (i : Fin m) (xi : EuclideanSpace ℝ (Fin (n i))) :
    EuclideanSpace ℝ (Fin (n i)) := WithLp.toLp 2 (fun k ↦ eval xi (f i k))
/-- Coordinate formula for `subsysFieldEval`. -/
@[simp, grind =] theorem subsysFieldEval_apply (i : Fin m) (xi : EuclideanSpace ℝ (Fin (n i)))
    (k : Fin (n i)) : subsysFieldEval f i xi k = eval xi (f i k) := rfl
/-- Evaluation of the interaction polynomial vector field `g i`. -/
noncomputable def interactionEval (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    EuclideanSpace ℝ (Fin (n i)) := WithLp.toLp 2 (fun k ↦ eval x (g i k))
/-- Coordinate formula for `interactionEval`. -/
@[simp, grind =] theorem interactionEval_apply (i : Fin m)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) (k : Fin (n i)) :
    interactionEval g i x k = eval x (g i k) := rfl
/-- Evaluation of the full interconnected polynomial vector field `f + g`. -/
noncomputable def fullInterconnectedEval (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    EuclideanSpace ℝ (Σ j, Fin (n j)) :=
  WithLp.toLp 2 (fun p ↦ eval x (fullInterconnectedField f g p))
/-- Definitional formula for `fullInterconnectedEval`. -/
theorem fullInterconnectedEval_def (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    fullInterconnectedEval f g x =
      WithLp.toLp 2 (fun p ↦ eval x (fullInterconnectedField f g p)) := rfl
/-- Coordinatewise evaluation of `fullInterconnectedEval`. -/
@[simp, grind =] theorem fullInterconnectedEval_apply (x : EuclideanSpace ℝ (Σ j, Fin (n j)))
    (i : Fin m) (k : Fin (n i)) : fullInterconnectedEval f g x ⟨i, k⟩ =
      eval (subsysProj n i x) (f i k) + eval x (g i k) := by
  rw [fullInterconnectedEval_def]
  simp [fullInterconnectedField_apply, MvPolynomial.eval_rename]; rfl
/-- Projection of `fullInterconnectedEval` onto subsystem `i` splits as `f_i + g_i`. -/
theorem subsysProj_fullInterconnectedEval (x : EuclideanSpace ℝ (Σ j, Fin (n j))) (i : Fin m) :
    subsysProj n i (fullInterconnectedEval f g x) =
      subsysFieldEval f i (subsysProj n i x) + interactionEval g i x := by ext k; simp
/-- Polynomial Lie derivative `∇V_i(x_i)^T (f_i(x_i) + g_i(x))` of subsystem `i`. -/
noncomputable def subsysLieDeriv (i : Fin m) : MvPolynomial (Σ j, Fin (n j)) ℝ :=
  ∑ k : Fin (n i), rename (Sigma.mk i) (pderiv k (V i)) * (rename (Sigma.mk i) (f i k) + g i k)
/-- Definitional formula for `subsysLieDeriv`. -/
theorem subsysLieDeriv_def (i : Fin m) : subsysLieDeriv V f g i = ∑ k : Fin (n i),
    rename (Sigma.mk i) (pderiv k (V i)) * (rename (Sigma.mk i) (f i k) + g i k) := rfl
/-- Evaluation of `subsysLieDeriv` in coordinates. -/
@[simp, grind =] theorem eval_subsysLieDeriv (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    eval x (subsysLieDeriv V f g i) = ∑ k : Fin (n i), eval (subsysProj n i x) (pderiv k (V i)) *
      (eval (subsysProj n i x) (f i k) + eval x (g i k)) := by
  simp only [subsysLieDeriv_def, map_sum, map_mul, map_add, MvPolynomial.eval_rename]; rfl
/-- `subsysLieDeriv` equals the inner product of `euclideanGrad (V i)` with subsystem velocity. -/
theorem eval_subsysLieDeriv_eq_inner_euclideanGrad (i : Fin m)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) : eval x (subsysLieDeriv V f g i) =
      ⟪(V i).euclideanGrad (subsysProj n i x),
        subsysFieldEval f i (subsysProj n i x) + interactionEval g i x⟫ := by
  rw [eval_subsysLieDeriv, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
/-- Derivative of `subsysEval V i (x ·)` along a curve with velocity `fullInterconnectedEval`. -/
theorem eval_fullInterconnectedField_derivWithin {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (fullInterconnectedEval f g (x t)) s t) (i : Fin
    m) : HasDerivWithinAt (fun τ ↦ subsysEval V i (x τ)) (∑ k : Fin (n i), eval (subsysProj n i (x
    t)) (pderiv k (V i)) * (eval (subsysProj n i (x t)) (f i k) + eval (x t) (g i k))) s t := by
  refine ((hasFDerivAt_mvPolynomial_eval_euclidean (V i) (subsysProj n i
    (x t))).comp_hasDerivWithinAt t ((hasFDerivAt_subsysProj n i (x t)).comp_hasDerivWithinAt t
      hx)).congr_deriv ?_
  rw [MvPolynomial.fderiv_eval_euclidean_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp
/-- Two-sided derivative form of `eval_fullInterconnectedField_derivWithin`. -/
theorem eval_fullInterconnectedField_deriv {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))} {t : ℝ}
    (hx : HasDerivAt x (fullInterconnectedEval f g (x t)) t) (i : Fin m) : HasDerivAt (fun τ ↦
    subsysEval V i (x τ)) (∑ k : Fin (n i), eval (subsysProj n i (x t)) (pderiv k (V i)) * (eval
    (subsysProj n i (x t)) (f i k) + eval (x t) (g i k))) t := by
  rw [← hasDerivWithinAt_univ] at hx ⊢; exact eval_fullInterconnectedField_derivWithin V f g hx i
/-- Continuity of `fullInterconnectedEval f g`. -/
theorem continuous_fullInterconnectedEval : Continuous (fullInterconnectedEval f g) :=
  (EuclideanSpace.equiv (Σ j, Fin (n j)) ℝ).symm.continuous.comp (continuous_pi fun p ↦ (
    MvPolynomial.continuous_eval (fullInterconnectedField f g p)).comp
      (EuclideanSpace.equiv (Σ j, Fin (n j)) ℝ).continuous)
/-- Local Lipschitz bound of `fullInterconnectedEval f g` on `closedBall 0 R`. -/
theorem exists_lipschitzOnWith_closedBall_fullInterconnectedEval (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fullInterconnectedEval f g) (closedBall 0 R) := by
  let σ := (Σ j, Fin (n j)); let E := EuclideanSpace ℝ σ
  let F : E →L[ℝ] (σ → ℝ) := (EuclideanSpace.equiv σ ℝ).toContinuousLinearMap
  choose M hM using fun p q ↦ ((isCompact_closedBall (0 : E) R).image
    (((MvPolynomial.continuous_eval (pderiv q (fullInterconnectedField f g p))).comp
      (EuclideanSpace.equiv σ ℝ).continuous).norm)).bddAbove
  let Mmax : ℝ := ∑ p : σ, ∑ q : σ, max (M p q) 0
  have hMmax : 0 ≤ Mmax := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hC : ∀ x ∈ closedBall (0 : E) R, ‖ContinuousLinearMap.pi fun p ↦ (∑ q, eval (x : σ → ℝ)
      (pderiv q (fullInterconnectedField f g p)) • (ContinuousLinearMap.proj q : (σ → ℝ) →L[ℝ]
        ℝ)).comp F‖₊ ≤ Mmax.toNNReal := fun x hx ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal Mmax hMmax, coe_nnNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hMmax fun v ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hMmax (norm_nonneg v))).mpr fun p ↦ ?_
    rw [ContinuousLinearMap.pi_apply]
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    calc ‖∑ q, eval (x : σ → ℝ) (pderiv q (fullInterconnectedField f g p)) * F v q‖
        ≤ ∑ q, ‖eval (x : σ → ℝ) (pderiv q (fullInterconnectedField f g p)) * F v q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ q, max (M p q) 0 * ‖v‖ := Finset.sum_le_sum fun q _ ↦ by
          rw [norm_mul]; exact mul_le_mul ((hM p q ⟨x, hx, rfl⟩).trans (le_max_left _ _))
            (PiLp.norm_apply_le v q) (norm_nonneg _) (le_max_right _ _)
      _ ≤ Mmax * ‖v‖ := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun p' _ ↦
            Finset.sum_nonneg fun q _ ↦ le_max_right (M p' q) 0) (Finset.mem_univ p))
            (norm_nonneg v)
  exact ⟨_, ((EuclideanSpace.equiv σ ℝ).symm : (σ → ℝ) →L[ℝ] E).lipschitzWith.comp_lipschitzOnWith
    ((convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (fun x _ ↦
      (hasFDerivAt_pi.mpr fun p ↦ ((fullInterconnectedField f g p).hasFDerivAt_eval
        (x : σ → ℝ)).comp x F.hasFDerivAt).hasFDerivWithinAt) hC)⟩
/-- Minimal set of neighbors of subsystem `i` via `MvPolynomial.vars`. -/
noncomputable def neighborSet (i : Fin m) : Finset (Fin m) := insert i (Finset.univ.filter fun j ↦
  ∃ (k : Fin (n i)) (r : Fin (n j)), (⟨j, r⟩ : Σ l, Fin (n l)) ∈ (g i k).vars)
/-- A neighborhood map `N` scopes `g` if `i ∈ N i` and every variable in `g i k` lies in `N i`. -/
def HasNeighborScope (N : Fin m → Finset (Fin m)) : Prop :=
  ∀ i, i ∈ N i ∧ ∀ (k : Fin (n i)) (v : Σ j, Fin (n j)), v ∈ (g i k).vars → v.1 ∈ N i
/-- Definitional expansion of `HasNeighborScope`. -/
theorem hasNeighborScope_def (N : Fin m → Finset (Fin m)) : HasNeighborScope g N = (∀ i,
    i ∈ N i ∧ ∀ (k : Fin (n i)) (v : Σ j, Fin (n j)), v ∈ (g i k).vars → v.1 ∈ N i) := rfl
end
/-- Characterization of `HasNeighborScope`. -/
@[simp, grind =] theorem hasNeighborScope_iff {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j))
    ℝ} {N : Fin m → Finset (Fin m)} : HasNeighborScope g N ↔ ∀ i, i ∈ N i ∧ ∀ (k : Fin (n i)) (v :
    Σ j, Fin (n j)), v ∈ (g i k).vars → v.1 ∈ N i := Iff.rfl
/-- `neighborSet g` satisfies `HasNeighborScope g (neighborSet g)`. -/
theorem hasNeighborScope_neighborSet (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) :
    HasNeighborScope g (neighborSet g) := fun i ↦ ⟨Finset.mem_insert_self i _, fun k ⟨j, r⟩ hv ↦
  Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, r, hv⟩)⟩
section
variable {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
/-- `neighborSet g i` is the minimal neighbor set satisfying `HasNeighborScope g`. -/
theorem neighborSet_subset_of_hasNeighborScope (hN : HasNeighborScope g N) (i : Fin m) :
    neighborSet g i ⊆ N i := fun j hj ↦
  (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ (hN i).1) fun hj' ↦ by
    obtain ⟨_, k, r, hr⟩ := Finset.mem_filter.mp hj'; exact (hN i).2 k ⟨j, r⟩ hr
/-- Under `HasNeighborScope g N`, `interactionEval g i x` depends only on `N i` coordinates. -/
theorem interactionEval_eq_of_eqOn_neighborScope (hN : HasNeighborScope g N) (i : Fin m)
    {x x' : EuclideanSpace ℝ (Σ j, Fin (n j))}
    (heq : ∀ j ∈ N i, subsysProj n j x = subsysProj n j x') :
    interactionEval g i x = interactionEval g i x' := by
  ext k; exact eval_eq_of_eq_on_vars (g i k) fun ⟨j, r⟩ hv ↦
    congrArg (fun z : EuclideanSpace ℝ (Fin (n j)) ↦ z r) (heq j ((hN i).2 k ⟨j, r⟩ hv))
end
/-- Semantic characterization of `neighborSet g i`. -/
theorem mem_neighborSet_iff_semantic (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (i j :
    Fin m) : j ∈ neighborSet g i ↔ j = i ∨ ∃ (k : Fin (n i)) (x x' : EuclideanSpace ℝ (Σ l, Fin (n
    l))), (∀ l ≠ j, subsysProj n l x = subsysProj n l x') ∧ eval x (g i k) ≠ eval x' (g i k) := by
  rw [neighborSet, Finset.mem_insert, Finset.mem_filter]
  refine or_congr_right ⟨fun ⟨_, k, r, hr⟩ ↦ ?_, fun ⟨k, x, x', hagree, hne⟩ ↦ ?_⟩
  · obtain ⟨x, x', hagree, hne⟩ := (mem_vars_iff_exists_eval_ne (g i k) ⟨j, r⟩).mp hr
    exact ⟨k, WithLp.toLp 2 x, WithLp.toLp 2 x', fun l hl ↦ by
      ext s; exact hagree ⟨l, s⟩ fun heq ↦ hl (congrArg Sigma.fst heq), hne⟩
  · refine ⟨Finset.mem_univ j, ?_⟩; by_contra! hno
    exact hne (eval_eq_of_eq_on_vars (g i k) fun ⟨l, s⟩ hv ↦ by
      by_cases hlj : l = j
      · subst hlj; exact False.elim (hno k s hv)
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin (n l)) ↦ z s) (hagree l hlj))
end
end Decomposition

/-! ### 2. Initial Lyapunov Certification and Asymptotic Equivalence -/
section InitialLyapunovAndEquiv
section
variable {E : Type*} [Zero E]
/-- Positive definiteness of a real-valued function on a domain `D` containing `0`. -/
def IsSubsysPosDefOn (D : Set E) (f : E → ℝ) : Prop :=
  (0 : E) ∈ D ∧ f 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < f x
/-- Definitional formula for `IsSubsysPosDefOn`. -/
theorem isSubsysPosDefOn_def (D : Set E) (f : E → ℝ) :
    IsSubsysPosDefOn D f = ((0 : E) ∈ D ∧ f 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < f x) := rfl
/-- Characterization of `IsSubsysPosDefOn`. -/
@[simp, grind =] theorem isSubsysPosDefOn_iff {D : Set E} {f : E → ℝ} :
    IsSubsysPosDefOn D f ↔ (0 : E) ∈ D ∧ f 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < f x := Iff.rfl
end
/-- Initial isolated subsystem SOS Lyapunov conditions on `{x | p(x) ≤ β}`. -/
def IsSubsysInitLyapunovSOS {k : ℕ} (V : MvPolynomial (Fin k) ℝ)
    (f : Fin k → MvPolynomial (Fin k) ℝ) (φ₁ φ₂ p : MvPolynomial (Fin k) ℝ) (β : ℝ) : Prop :=
  0 < β ∧ eval (0 : Fin k → ℝ) V = 0 ∧ (∀ j : Fin k, eval (0 : Fin k → ℝ) (f j) = 0) ∧
    IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin k) ↦ eval x φ₁) ∧
    IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin k) ↦ eval x φ₂) ∧
    IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin k) ↦ eval x p) ∧
    V - φ₁ ∈ quadraticModuleClosure {C β - p} ∧
    (-∑ j : Fin k, pderiv j V * f j) - φ₂ ∈ quadraticModuleClosure {C β - p}
/-- Definitional formula for `IsSubsysInitLyapunovSOS`. -/
theorem isSubsysInitLyapunovSOS_def {k : ℕ} (V : MvPolynomial (Fin k) ℝ) (f : Fin k → MvPolynomial
    (Fin k) ℝ) (φ₁ φ₂ p : MvPolynomial (Fin k) ℝ) (β : ℝ) : IsSubsysInitLyapunovSOS V f φ₁ φ₂ p β =
    (0 < β ∧ eval (0 : Fin k → ℝ) V = 0 ∧ (∀ j : Fin k, eval (0 : Fin k → ℝ) (f j) = 0) ∧
    IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin k) ↦ eval x φ₁) ∧ IsSubsysPosDefOn univ
    (fun x : EuclideanSpace ℝ (Fin k) ↦ eval x φ₂) ∧ IsSubsysPosDefOn univ (fun x : EuclideanSpace
    ℝ (Fin k) ↦ eval x p) ∧ V - φ₁ ∈ quadraticModuleClosure {C β - p} ∧ (-∑ j : Fin k, pderiv j V *
    f j) - φ₂ ∈ quadraticModuleClosure {C β - p}) := rfl
private lemma eval_nonneg_of_mem_quadraticModuleClosure_sub {σ : Type*} {p q : MvPolynomial σ ℝ}
    {β : ℝ} (hq : q ∈ quadraticModuleClosure {C β - p}) {x : σ → ℝ} (hx : eval x p ≤ β) :
    0 ≤ eval x q :=
  (show x ∈ basicClosedSet (quadraticModuleClosure {C β - p} : Set (MvPolynomial σ ℝ)) by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]; rintro g rfl
    rw [map_sub, MvPolynomial.eval_C]; linarith) q hq
/-- Initial SOS Lyapunov certification implies local asymptotic stability of `0` for `x' = f(x)`. -/
theorem isLocalAsympStable_of_isSubsysInitLyapunovSOS {k : ℕ} {V : MvPolynomial (Fin k) ℝ}
    {f : Fin k → MvPolynomial (Fin k) ℝ} {φ₁ φ₂ p : MvPolynomial (Fin k) ℝ} {β : ℝ}
    (hcert : IsSubsysInitLyapunovSOS V f φ₁ φ₂ p β) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
      (0 : EuclideanSpace ℝ (Fin k)) ∈ ball 0 r ∩ {x : EuclideanSpace ℝ (Fin k) | eval x V < ε} ∧
      IsOpen (ball (0 : EuclideanSpace ℝ (Fin k)) r ∩
        {x : EuclideanSpace ℝ (Fin k) | eval x V < ε}) ∧
      (∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin k), ContinuousOn x (Ici 0) →
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (WithLp.toLp 2 fun j ↦ eval (x t) (f j)) (Ici 0) t) →
        ‖x 0‖ < η → ∀ t ≥ (0 : ℝ), ‖x t‖ < δ) ∧
      (∀ x : ℝ → EuclideanSpace ℝ (Fin k), ContinuousOn x (Ici 0) →
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (WithLp.toLp 2 fun j ↦ eval (x t) (f j)) (Ici 0) t) →
        x 0 ∈ ball 0 r ∩ {y : EuclideanSpace ℝ (Fin k) | eval y V < ε} →
        Tendsto x atTop (𝓝 0)) := by
  rcases hcert with ⟨hβ, hV0, _, hφ₁, hφ₂, hp, hV_qm, hdV_qm⟩
  let fEval (x : EuclideanSpace ℝ (Fin k)) := WithLp.toLp 2 fun j ↦ eval x (f j)
  let VFun (x : EuclideanSpace ℝ (Fin k)) := eval x V
  have hV_cont : Continuous VFun :=
    (MvPolynomial.continuous_eval V).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous
  have hf_cont : Continuous fEval := (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (MvPolynomial.continuous_eval (f j)).comp
      (EuclideanSpace.equiv (Fin k) ℝ).continuous)
  have hV_pos_Ω x (hx : x ∈ {x : EuclideanSpace ℝ (Fin k) | eval x p < β}) (hne : x ≠ 0) :
      0 < VFun x := by
    have hqm := eval_nonneg_of_mem_quadraticModuleClosure_sub hV_qm (le_of_lt hx)
    rw [map_sub] at hqm; exact lt_of_lt_of_le (hφ₁.2.2 x (mem_univ x) hne) (by linarith)
  obtain ⟨r, hr_pos, ε, hε_pos, hU_open, hU_mem, hU_sub, hcb_sub, hK_comp, hsphere⟩ :=
    PaperLib.Dynamics.exists_local_invariant_sublevel (W := univ) univ_mem
      (isOpen_lt ((MvPolynomial.continuous_eval p).comp
        (EuclideanSpace.equiv (Fin k) ℝ).continuous) continuous_const)
      (by change eval ((0 : EuclideanSpace ℝ (Fin k)) : Fin k → ℝ) p < β; linarith [hp.2.1])
      hV_cont.continuousOn (by simpa [VFun] using hV0) hV_pos_Ω
  have hcb_Ω : closedBall (0 : EuclideanSpace ℝ (Fin k)) r ⊆ {x | eval x p < β} :=
    hcb_sub.trans inter_subset_right
  have hdV_deriv x t (ht : 0 ≤ t) (hx : HasDerivWithinAt x (fEval (x t)) (Ici 0) t) :
      HasDerivWithinAt (fun s ↦ VFun (x s)) (∑ j, eval (x t) (pderiv j V) * eval (x t) (f j))
        (Ici t) t := ((hasFDerivAt_mvPolynomial_eval_euclidean V (x t)).comp_hasDerivWithinAt t
    (hx.mono (Ici_subset_Ici.mpr ht))).congr_deriv
      (MvPolynomial.fderiv_eval_euclidean_apply V (x t) (fEval (x t)))
  have hdV_le (y : EuclideanSpace ℝ (Fin k)) (hy : y ∈ closedBall 0 r) :
      ∑ j, eval y (pderiv j V) * eval y (f j) ≤ -eval y φ₂ := by
    have hqm := eval_nonneg_of_mem_quadraticModuleClosure_sub hdV_qm (le_of_lt (hcb_Ω hy))
    simp only [map_sub, map_neg, map_sum, map_mul] at hqm
    change _ ≤ -eval (y : Fin k → ℝ) φ₂; linarith
  have hφ₂_nn (y : EuclideanSpace ℝ (Fin k)) : 0 ≤ eval y φ₂ := (eq_or_ne y 0).elim
    (fun h ↦ by rw [h]; exact hφ₂.2.1.symm.le) (fun h ↦ (hφ₂.2.2 y (mem_univ _) h).le)
  have hinv_sub (r' ε' : ℝ) (hr' : r' ≤ r) (hsph : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) r',
      ε' < VFun y) {x : ℝ → EuclideanSpace ℝ (Fin k)} (hx_cont : ContinuousOn x (Ici 0))
      (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (fEval (x t)) (Ici 0) t)
      (hx0_mem : x 0 ∈ PaperLib.Dynamics.localSublevelSet 0 VFun r' ε') :=
    PaperLib.Dynamics.localSublevel_forwardInvariant hV_cont.continuousOn hsph hx_cont hx0_mem
      fun s hs hball ↦ ⟨_, by linarith [hdV_le (x s) ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall hr')) hball), hφ₂_nn (x s)],
        hdV_deriv x s hs (hx_deriv s hs)⟩
  refine ⟨r, hr_pos, ε, hε_pos, hU_mem, hU_open, fun δ hδ ↦ ?_, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  · let r₁ := min r (δ / 2); obtain ⟨ε₁, hε₁_pos, hsphere₁⟩ : ∃ ε₁ > (0 : ℝ),
        ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) r₁, ε₁ < VFun y := by
      by_cases hne : (sphere (0 : EuclideanSpace ℝ (Fin k)) r₁).Nonempty
      · obtain ⟨y₀, hy₀, hy₀_min⟩ := (isCompact_sphere 0 r₁).exists_isMinOn hne hV_cont.continuousOn
        have hpos := hV_pos_Ω y₀ (hcb_Ω (closedBall_subset_closedBall (min_le_left _ _)
          (sphere_subset_closedBall hy₀))) fun h0 ↦ by
            have := mem_sphere.mp hy₀; rw [h0, dist_self] at this
            linarith [lt_min hr_pos (half_pos hδ)]
        exact ⟨VFun y₀ / 2, half_pos hpos, fun y hy ↦ by
          have hle : VFun y₀ ≤ VFun y := hy₀_min hy; linarith⟩
      · exact ⟨1, one_pos, fun y hy ↦ False.elim (hne ⟨y, hy⟩)⟩
    obtain ⟨η₁, hη₁_pos, hV_ball⟩ :=
      continuousAt_iff.mp (hV_cont.continuousAt : ContinuousAt VFun 0) ε₁ hε₁_pos
    refine ⟨min r₁ η₁, lt_min (lt_min hr_pos (half_pos hδ)) hη₁_pos, fun x hx_cont hx_deriv hx0
      t ht ↦ ?_⟩
    have hlt := hV_ball (by simpa [dist_zero_right] using hx0.trans_le (min_le_right _ _))
    rw [Real.dist_eq, show VFun 0 = 0 from hV0, sub_zero] at hlt
    have hinv := hinv_sub r₁ ε₁ (min_le_left _ _) hsphere₁ hx_cont hx_deriv
      (PaperLib.Dynamics.mem_localSublevelSet_iff.mpr ⟨(by
        rw [dist_zero_right]; exact le_of_lt (hx0.trans_le (min_le_left _ _))),
        (le_abs_self _).trans hlt.le⟩)
    simpa [dist_zero_right] using
      ((mem_ball.mp (hinv.1 t ht).1).trans_le (min_le_right _ _)).trans (half_lt_self hδ)
  · have hinv := hinv_sub r ε le_rfl hsphere hx_cont hx_deriv (hU_sub hx0)
    refine PaperLib.Dynamics.tendsto_of_local_lasalle hK_comp hf_cont.continuousOn (fun t ht ↦
      PaperLib.Dynamics.mem_localSublevelSet_iff.mpr
        ⟨(mem_ball.mp (hinv.1 t ht).1).le, (hinv.1 t ht).2⟩)
      hx_deriv hV_cont.continuousOn (by simpa [VFun] using hV0)
      (fun p hp hne ↦ hV_pos_Ω p (hcb_Ω hp.1) hne) hinv.2 fun z_tilde hztM hzd hconst ↦ ?_
    have hderiv0 := ((hdV_deriv z_tilde 0 le_rfl (hzd 0 le_rfl).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 0)).symm.trans (((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (VFun
      (z_tilde 0))).congr (fun s hs ↦ hconst s hs) rfl).derivWithin (uniqueDiffWithinAt_Ici 0))
    have hz0 : z_tilde 0 = 0 := by
      by_contra hne; exact (hφ₂.2.2 (z_tilde 0) (mem_univ _) hne).not_ge
        (by linarith [hdV_le (z_tilde 0) (hztM 0 le_rfl).1])
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ by
      symm; by_contra hne; exact (hV_pos_Ω (z_tilde t) (hcb_Ω (hztM t ht).1) hne).ne'
        (by rw [hconst t ht, hz0]; exact hV0)⟩)
/-- Compact sublevel `V y ≤ γ` + positive definiteness implies `V(y(t)) → 0` yields `y(t) → 0`. -/
theorem tendsto_subsys_zero_of_tendsto_lyap_of_eventually_le {k : ℕ}
    {V : EuclideanSpace ℝ (Fin k) → ℝ} {γ : ℝ} (hV_cont : ContinuousOn V {y | V y ≤ γ})
    (hV_pos : ∀ y, V y ≤ γ → y ≠ 0 → 0 < V y) (hV_compact : IsCompact {y | V y ≤ γ})
    {y : ℝ → EuclideanSpace ℝ (Fin k)} (hy_ev : ∀ᶠ t in atTop, V (y t) ≤ γ)
    (hV_tend : Tendsto (fun t ↦ V (y t)) atTop (𝓝 0)) : Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > (0 : ℝ), ∀ z, V z ≤ γ → V z < δ → z ∈ ball 0 ε := by
    rcases ({y : EuclideanSpace ℝ (Fin k) | V y ≤ γ} ∩ (ball 0 ε)ᶜ).eq_empty_or_nonempty with
      hemp | hne
    · exact ⟨1, one_pos, fun z hz _ ↦ by
        by_contra hnot; exact (eq_empty_iff_forall_notMem.mp hemp z) ⟨hz, hnot⟩⟩
    · obtain ⟨z₀, hz₀, hz₀_min⟩ := (hV_compact.inter_right
        isOpen_ball.isClosed_compl).exists_isMinOn hne (hV_cont.mono inter_subset_left)
      exact ⟨V z₀, hV_pos z₀ hz₀.1 fun h0 ↦ hz₀.2 (h0 ▸ mem_ball_self hε),
        fun z hz hlt ↦ by by_contra hnot; exact not_lt_of_ge (hz₀_min ⟨hz, hnot⟩) hlt⟩
  obtain ⟨T, hT⟩ := (hy_ev.and (hV_tend.eventually (Iio_mem_nhds hδ_pos))).exists_forall_of_atTop
  exact ⟨T, fun t ht ↦ by simpa [dist_zero_right] using hδ (y t) (hT t ht).1 (hT t ht).2⟩
/-- Asymptotic equivalence between `x(t) → 0` and `∀ i, V_i(x_i(t)) → 0` on compact sublevels. -/
theorem tendsto_zero_iff_forall_tendsto_lyap {m : ℕ} {n : Fin m → ℕ} {V : ∀ i, EuclideanSpace ℝ
    (Fin (n i)) → ℝ} {γ : Fin m → ℝ} (hV_cont : ∀ i, Continuous (V i)) (hV0 : ∀ i, V i 0 = 0)
    (hV_pos : ∀ i y, V i y ≤ γ i → y ≠ 0 → 0 < V i y) (hV_compact : ∀ i, IsCompact {y | V i y ≤ γ
    i}) (hγ_pos : ∀ i, 0 < γ i) (x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))) : Tendsto x atTop (𝓝 0)
    ↔ ∀ i, Tendsto (fun t ↦ V i (subsysProj n i (x t))) atTop (𝓝 0) :=
  (tendsto_total_zero_iff_forall_subsysProj x).trans (forall_congr' fun i ↦
    ⟨fun hi ↦ by simpa only [hV0 i, Function.comp_def] using ((hV_cont i).tendsto 0).comp hi,
     fun hVi ↦ tendsto_subsys_zero_of_tendsto_lyap_of_eventually_le (hV_cont i).continuousOn
      (hV_pos i) (hV_compact i) (hVi.eventually (Iic_mem_nhds (hγ_pos i))) hVi⟩)
end InitialLyapunovAndEquiv

/-! ### 3. Stability Under Interactions (Section IV-A, Lemma 1, Appendix A, and Footnote 5) -/
section StabilityUnderInteractions

section
variable {m : ℕ} {n : Fin m → ℕ}
section
variable (V : ∀ i, EuclideanSpace ℝ (Fin (n i)) → ℝ)
/-- Annular test domain `D_i^k` of subsystem `i` at stage `k`. -/
def annularDomain (ε : Fin m → ℕ → ℝ) (i : Fin m) (k : ℕ) :
    Set (EuclideanSpace ℝ (Σ j, Fin (n j))) := {x | ε i (k + 1) ≤ V i (subsysProj n i x) ∧
  V i (subsysProj n i x) ≤ ε i k ∧ ∀ j ≠ i, V j (subsysProj n j x) ≤ ε j k}
/-- Definitional formula for `annularDomain`. -/
theorem annularDomain_def (ε : Fin m → ℕ → ℝ) (i : Fin m) (k : ℕ) : annularDomain V ε i k =
    {x | ε i (k + 1) ≤ V i (subsysProj n i x) ∧ V i (subsysProj n i x) ≤ ε i k ∧
      ∀ j ≠ i, V j (subsysProj n j x) ≤ ε j k} := rfl
/-- Product sublevel domain `{x | ∀ i, V_i(x_i) ≤ γ_i}`. -/
def sublevelDomain (γ : Fin m → ℝ) : Set (EuclideanSpace ℝ (Σ j, Fin (n j))) :=
  {x | ∀ i, V i (subsysProj n i x) ≤ γ i}
/-- Definitional formula for `sublevelDomain`. -/
theorem sublevelDomain_def (γ : Fin m → ℝ) :
    sublevelDomain V γ = {x | ∀ i, V i (subsysProj n i x) ≤ γ i} := rfl
/-- `annularDomain V ε i k ⊆ sublevelDomain V (fun j ↦ ε j k)`. -/
theorem annularDomain_subset_sublevelDomain (ε : Fin m → ℕ → ℝ) (i : Fin m) (k : ℕ) :
    annularDomain V ε i k ⊆ sublevelDomain V (fun j ↦ ε j k) := fun _ hx j ↦
  (eq_or_ne j i).elim (fun h ↦ h ▸ hx.2.1) (fun h ↦ hx.2.2 j h)
end
/-- Membership characterization for `annularDomain`. -/
@[simp, grind =] theorem mem_annularDomain_iff {V : ∀ i, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {ε : Fin m → ℕ → ℝ} {i : Fin m} {k : ℕ} {x : EuclideanSpace ℝ (Σ j, Fin (n j))} :
    x ∈ annularDomain V ε i k ↔ ε i (k + 1) ≤ V i (subsysProj n i x) ∧
      V i (subsysProj n i x) ≤ ε i k ∧ ∀ j ≠ i, V j (subsysProj n j x) ≤ ε j k := Iff.rfl
/-- Membership characterization for `sublevelDomain`. -/
@[simp, grind =] theorem mem_sublevelDomain_iff {V : ∀ i, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {γ : Fin m → ℝ} {x : EuclideanSpace ℝ (Σ j, Fin (n j))} :
    x ∈ sublevelDomain V γ ↔ ∀ i, V i (subsysProj n i x) ≤ γ i := Iff.rfl
/-- Compactness of `sublevelDomain V γ` when each `{y | V i y ≤ γ i}` is compact. -/
theorem isCompact_sublevelDomain {V : ∀ i, EuclideanSpace ℝ (Fin (n i)) → ℝ} {γ : Fin m → ℝ}
    (hV_compact : ∀ i, IsCompact {y | V i y ≤ γ i}) : IsCompact (sublevelDomain V γ) :=
  isCompact_setOf_forall_subsysProj n (fun i ↦ {y | V i y ≤ γ i}) hV_compact
/-- Compactness of `annularDomain V ε i k`. -/
theorem isCompact_annularDomain {V : ∀ i, EuclideanSpace ℝ (Fin (n i)) → ℝ} {ε : Fin m → ℕ → ℝ}
    (hV_cont : ∀ i, Continuous (V i)) (hε_anti : ∀ i, Antitone (ε i)) (hV_compact : ∀ i, IsCompact
    {y | V i y ≤ ε i 0}) (i : Fin m) (k : ℕ) : IsCompact (annularDomain V ε i k) :=
  (isCompact_sublevelDomain hV_compact).of_isClosed_subset (by
    rw [show annularDomain V ε i k = {x | ε i (k + 1) ≤ V i (subsysProj n i x)} ∩
        ({x | V i (subsysProj n i x) ≤ ε i k} ∩
          ⋂ j ∈ {j : Fin m | j ≠ i}, {x | V j (subsysProj n j x) ≤ ε j k}) by ext x; simp]
    exact (isClosed_le continuous_const ((hV_cont i).comp (continuous_subsysProj n i))).inter
      ((isClosed_le ((hV_cont i).comp (continuous_subsysProj n i)) continuous_const).inter
        (isClosed_biInter fun j _ ↦
          isClosed_le ((hV_cont j).comp (continuous_subsysProj n j)) continuous_const)))
    fun x hx j ↦
      (annularDomain_subset_sublevelDomain V ε i k hx j).trans (hε_anti j (Nat.zero_le k))
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Forward ODE trajectory on `[0, ∞)` for a vector field `F`. -/
def IsInterconnectedForwardSol (F : E → E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (F (x t)) (Ici 0) t
/-- Definitional formula for `IsInterconnectedForwardSol`. -/
theorem isInterconnectedForwardSol_def (F : E → E) (x : ℝ → E) : IsInterconnectedForwardSol F x =
    (ContinuousOn x (Ici 0) ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (F (x t)) (Ici 0) t) := rfl
/-- Lyapunov stability of the origin on a domain `D` for `F`. -/
def IsInterconnectedLyapunovStableIn (F : E → E) (D : Set E) : Prop := ∀ r > (0 : ℝ), ∃ δ > (0 : ℝ),
  ∀ x, IsInterconnectedForwardSol F x → x 0 ∈ D → ‖x 0‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t‖ < r
/-- Asymptotic stability of the origin on a domain `D` for `F`. -/
def IsInterconnectedAsympStableIn (F : E → E) (D : Set E) : Prop :=
  IsInterconnectedLyapunovStableIn F D ∧
    ∀ x, IsInterconnectedForwardSol F x → x 0 ∈ D → Tendsto x atTop (𝓝 0)
end
private lemma fold_max_bounds {α : Type*} (s : Finset α) (a₀ : ℝ) (f : α → ℝ) :
    a₀ ≤ s.fold max a₀ f ∧ ∀ x ∈ s, f x ≤ s.fold max a₀ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a t ha ih =>
    rw [Finset.fold_insert ha]; exact ⟨le_max_of_le_right ih.1, fun x hx ↦ (Finset.mem_insert.mp
      hx).elim (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ le_max_of_le_right (ih.2 x h))⟩
private lemma fold_max_lt {α : Type*} {s : Finset α} {a₀ B : ℝ} {f : α → ℝ}
    (ha₀ : a₀ < B) (hf : ∀ x ∈ s, f x < B) : s.fold max a₀ f < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha₀ | insert a t ha ih =>
    rw [Finset.fold_insert ha]; exact max_lt (hf a (Finset.mem_insert_self a t))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
private lemma antitone_ge_of_tendsto {ε : ℕ → ℝ} {L : ℝ} (hanti : Antitone ε)
    (hlim : Tendsto ε atTop (𝓝 L)) (k : ℕ) : L ≤ ε k := by
  by_contra! hlt; obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds hlt)).exists_forall_of_atTop
  linarith [hN (max k N) (le_max_right k N), hanti (le_max_left k N)]
private lemma continuous_finset_sum_priv {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma coupled_sublevel_forwardInvariant_Icc {m : ℕ} {h : Fin m → ℝ → ℝ} {a : Fin m → ℝ}
    {a₀ T : ℝ} (haT : a₀ ≤ T) (hh_cont : ∀ i, ContinuousOn (h i) (Icc a₀ T))
    (hh0 : ∀ i, h i a₀ ≤ a i) (hbd : ∀ i, ∀ s ∈ Ico a₀ T, (∀ j, h j s ≤ a j) → h i s = a i →
      ∃ d < (0 : ℝ), HasDerivWithinAt (h i) d (Ici s) s) : ∀ t ∈ Icc a₀ T, ∀ i, h i t ≤ a i := by
  let S : Set ℝ := {t ∈ Icc a₀ T | ∀ s ∈ Icc a₀ t, ∀ i, h i s ≤ a i}
  have hS0 : a₀ ∈ S := ⟨⟨le_rfl, haT⟩, fun s hs i ↦ by rw [le_antisymm hs.2 hs.1]; exact hh0 i⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩; let tbar := sSup S
  have htbar_ge := le_csSup hS_bdd hS0
  have htbar_le : tbar ≤ T := csSup_le ⟨a₀, hS0⟩ fun _ h ↦ h.1.2
  have htbar_all_lt s (hs : s ∈ Ico a₀ tbar) i : h i s ≤ a i := by
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup ⟨a₀, hS0⟩ hs.2; exact htS.2 s ⟨hs.1, hst.le⟩ i
  have htbar_at i : h i tbar ≤ a i := (eq_or_lt_of_le htbar_ge).elim
    (fun h_eq ↦ by rw [show tbar = a₀ from h_eq.symm]; exact hh0 i) fun hlt ↦ by
      have : (𝓝[Ico a₀ tbar] tbar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
      exact le_of_tendsto ((hh_cont i tbar ⟨htbar_ge, htbar_le⟩).mono fun s
        (hs : s ∈ Ico a₀ tbar) ↦ (⟨hs.1, hs.2.le.trans htbar_le⟩ : s ∈ Icc a₀ T))
        (eventually_nhdsWithin_of_forall fun s hs ↦ htbar_all_lt s hs i)
  have htbar_mem : tbar ∈ S := ⟨⟨htbar_ge, htbar_le⟩, fun s hs i ↦ (eq_or_lt_of_le hs.2).elim
    (fun h_eq ↦ h_eq ▸ htbar_at i) (fun hlt ↦ htbar_all_lt s ⟨hs.1, hlt⟩ i)⟩
  have htbar_eq : tbar = T := by
    by_contra hne; have htbar_lt : tbar < T := lt_of_le_of_ne htbar_le hne
    have h_each (i : Fin m) : ∀ᶠ s in 𝓝[Ici tbar] tbar, h i s ≤ a i := by
      rcases lt_or_eq_of_le (htbar_at i) with hlt | heq
      · exact (((hh_cont i).mono (Icc_subset_Icc_left htbar_ge)) tbar ⟨le_rfl, htbar_lt.le⟩
          |>.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGE htbar_lt))).eventually
            (Iic_mem_nhds hlt)
      · obtain ⟨d, hd, hderiv⟩ := hbd i tbar ⟨htbar_ge, htbar_lt⟩ htbar_at heq
        rw [show Ici tbar = insert tbar (Ioi tbar) by ext s; simp [le_iff_eq_or_lt, eq_comm],
          nhdsWithin_insert]
        refine ⟨le_of_eq heq, ?_⟩
        filter_upwards [((hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono tbar fun _ hs ↦ ⟨le_of_lt hs, ne_of_gt hs⟩)).eventually
            (Iio_mem_nhds hd), self_mem_nhdsWithin] with s hs hgt
        have hsp : 0 < s - tbar := sub_pos.mpr (mem_Ioi.mp hgt)
        linarith [(div_neg_iff.mp (by simpa [slope_def_field] using hs)).elim
          (fun h1 ↦ False.elim (not_lt_of_ge hsp.le h1.2)) (fun h2 ↦ h2.1)]
    obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsWithin_iff.mp (eventually_all.mpr h_each)
    have hδ'_pos : 0 < min (δ / 2) ((T - tbar) / 2) :=
      lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr htbar_lt))
    linarith [le_csSup hS_bdd (⟨⟨by linarith, by linarith [min_le_right (δ / 2) ((T - tbar) / 2)]⟩,
      fun s hs i ↦ (le_total s tbar).elim (fun hle ↦ htbar_mem.2 s ⟨hs.1, hle⟩ i) fun hge ↦
        hδ ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
               linarith [hs.2, min_le_left (δ / 2) ((T - tbar) / 2)], hge⟩ i⟩ :
      tbar + min (δ / 2) ((T - tbar) / 2) ∈ S)]
  exact fun t ht i ↦ htbar_mem.2 t ⟨ht.1, ht.2.trans_eq htbar_eq.symm⟩ i
private lemma coupled_sublevel_forwardInvariant {m : ℕ} {h : Fin m → ℝ → ℝ} {a : Fin m → ℝ} {a₀ :
    ℝ} (hh_cont : ∀ i, ContinuousOn (h i) (Ici a₀)) (hh0 : ∀ i, h i a₀ ≤ a i) (hbd : ∀ i, ∀ s ∈ Ici
    a₀, (∀ j, h j s ≤ a j) → h i s = a i → ∃ d < (0 : ℝ), HasDerivWithinAt (h i) d (Ici s) s) : ∀ t
    ≥ a₀, ∀ i, h i t ≤ a i := fun t ht i ↦
  coupled_sublevel_forwardInvariant_Icc ht (fun j ↦ (hh_cont j).mono Icc_subset_Ici_self) hh0
    (fun j s hs ↦ hbd j s hs.1) t ⟨ht, le_rfl⟩ i
section
variable {m : ℕ} {n : Fin m → ℕ} {V : ∀ i, EuclideanSpace ℝ (Fin (n i)) → ℝ}
  {V' : ∀ i, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ}
  {F : EuclideanSpace ℝ (Σ j, Fin (n j)) → EuclideanSpace ℝ (Σ j, Fin (n j))}
  {ε : Fin m → ℕ → ℝ}
private lemma forwardInvariant_sublevel_at (hV_deriv : ∀ i xi, HasFDerivAt (V i) (V' i xi) xi)
    (hε_anti : ∀ i, StrictAnti (ε i)) (hdec : ∀ i k, ∀ x ∈ annularDomain V ε i k, V' i (subsysProj
    n i x) (subsysProj n i (F x)) < 0) {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))} (hx_sol :
    IsInterconnectedForwardSol F x) (k : ℕ) (hx0 : x 0 ∈ sublevelDomain V (fun i ↦ ε i k)) : ∀ t ≥
    (0 : ℝ), x t ∈ sublevelDomain V (fun i ↦ ε i k) := fun t ht i ↦
  coupled_sublevel_forwardInvariant (h := fun j s ↦ V j (subsysProj n j (x s)))
    (a := fun j ↦ ε j k) (a₀ := 0) (fun j ↦ ((continuous_iff_continuousAt.mpr fun xi ↦
      (hV_deriv j xi).continuousAt).comp (continuous_subsysProj n j)).comp_continuousOn hx_sol.1)
    hx0 (fun j s hs hall heq ↦ ⟨_, hdec j k (x s)
      ⟨by rw [heq]; exact (hε_anti j (Nat.lt_succ_self k)).le, heq.le, fun l _ ↦ hall l⟩,
      (hV_deriv j (subsysProj n j (x s))).comp_hasDerivWithinAt s
        ((hasFDerivAt_subsysProj n j (x s)).comp_hasDerivWithinAt s
          ((hx_sol.2 s hs).mono (Ici_subset_Ici.mpr hs)))⟩) t ht i
section
variable (hV_deriv : ∀ i xi, HasFDerivAt (V i) (V' i xi) xi) (hV'_cont : ∀ i, Continuous (V' i))
  (hV_compact : ∀ i, IsCompact {y | V i y ≤ ε i 0}) (hε_anti : ∀ i, StrictAnti (ε i))
  (hF_cont : ContinuousOn F (sublevelDomain V (fun i ↦ ε i 0)))
  (hdec : ∀ i k, ∀ x ∈ annularDomain V ε i k, V' i (subsysProj n i x) (subsysProj n i (F x)) < 0)
include hV_deriv hV'_cont hV_compact hε_anti hF_cont hdec
private lemma sublevel_reach_and_stay_of_annular_neg {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hx_sol : IsInterconnectedForwardSol F x) {t_k : ℝ} (ht_k0 : 0 ≤ t_k) (i : Fin m) (k : ℕ)
    (ht_k : ∀ t ≥ t_k, x t ∈ sublevelDomain V (fun j ↦ ε j k)) :
    ∃ t₁ ≥ t_k, ∀ t ≥ t₁, V i (subsysProj n i (x t)) ≤ ε i (k + 1) := by
  have hV_cont j : Continuous (V j) :=
    continuous_iff_continuousAt.mpr fun xi ↦ (hV_deriv j xi).continuousAt
  have hVi_cont : ContinuousOn (fun s ↦ V i (subsysProj n i (x s))) (Ici t_k) := ((hV_cont i).comp
    (continuous_subsysProj n i)).comp_continuousOn (hx_sol.1.mono (Ici_subset_Ici.mpr ht_k0))
  have hVi_deriv s (hs : t_k ≤ s) : HasDerivWithinAt (fun τ ↦ V i (subsysProj n i (x τ))) (V' i
    (subsysProj n i (x s)) (subsysProj n i (F (x s)))) (Ici s) s := (hV_deriv i (subsysProj n i (x
    s))).comp_hasDerivWithinAt s ((hasFDerivAt_subsysProj n i (x s)).comp_hasDerivWithinAt s
    ((hx_sol.2 s (ht_k0.trans hs)).mono (Ici_subset_Ici.mpr (ht_k0.trans hs))))
  have hupward t₁ (ht₁ : t_k ≤ t₁) (hle1 : V i (subsysProj n i (x t₁)) ≤ ε i (k + 1)) : ∀ t ≥ t₁,
      V i (subsysProj n i (x t)) ≤ ε i (k + 1) := fun t ht ↦ coupled_sublevel_forwardInvariant
    (m := 1) (h := fun _ s ↦ V i (subsysProj n i (x s))) (a := fun _ ↦ ε i (k + 1)) (a₀ := t₁)
    (fun _ ↦ hVi_cont.mono (Ici_subset_Ici.mpr ht₁)) (fun _ ↦ hle1) (fun _ s hs _ heq ↦ ⟨_, hdec i
    k (x s) ⟨le_of_eq heq.symm, ht_k s (ht₁.trans hs) i, fun j _ ↦ ht_k s (ht₁.trans hs) j⟩,
    hVi_deriv s (ht₁.trans hs)⟩) t ht 0
  by_cases hnow : V i (subsysProj n i (x t_k)) ≤ ε i (k + 1)
  · exact ⟨t_k, le_rfl, hupward t_k le_rfl hnow⟩
  · push Not at hnow
    obtain ⟨y₀, hy₀, hy₀_max⟩ := (isCompact_annularDomain hV_cont (fun j ↦ (hε_anti j).antitone)
      hV_compact i k).exists_isMaxOn ⟨x t_k, hnow.le, ht_k t_k le_rfl i, fun j _ ↦
        ht_k t_k le_rfl j⟩ (((hV'_cont i).comp (continuous_subsysProj n i)).continuousOn.clm_apply
          ((continuous_subsysProj n i).comp_continuousOn (hF_cont.mono fun y hy j ↦
            (annularDomain_subset_sublevelDomain V ε i k hy j).trans
              ((hε_anti j).antitone (Nat.zero_le k)))))
    let rbar := V' i (subsysProj n i y₀) (subsysProj n i (F y₀))
    have hrbar_neg : rbar < 0 := hdec i k y₀ hy₀; let Tlen := (ε i k - ε i (k + 1)) / (-rbar) + 1
    have hTlen : 0 < Tlen := add_pos
      (div_pos (sub_pos.mpr (hε_anti i (Nat.lt_succ_self k))) (neg_pos.mpr hrbar_neg)) one_pos
    obtain ⟨t₁, ht₁, hle1⟩ : ∃ t₁ ∈ Icc t_k (t_k + Tlen),
        V i (subsysProj n i (x t₁)) ≤ ε i (k + 1) := by
      by_contra! hall_gt
      have hdrop := (PaperLib.Dynamics.antitoneOn_Icc_of_hasDerivWithinAt_nonpos
        ((hVi_cont.mono fun s (hs : s ∈ Icc t_k (t_k + Tlen)) ↦ hs.1).sub
          (continuousOn_const.mul continuousOn_id)) (fun s hs ↦
        (hVi_deriv s hs.1).sub (((hasDerivAt_id s).const_mul rbar).hasDerivWithinAt))
        (fun s hs ↦ by
          have : V' i (subsysProj n i (x s)) (subsysProj n i (F (x s))) ≤ rbar := hy₀_max
            ⟨(hall_gt s (Ico_subset_Icc_self hs)).le, ht_k s hs.1 i, fun j _ ↦ ht_k s hs.1 j⟩
          linarith)) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
            (by linarith)
      change V i (subsysProj n i (x (t_k + Tlen))) - rbar * (t_k + Tlen) ≤
        V i (subsysProj n i (x t_k)) - rbar * t_k at hdrop
      have hrr : rbar * ((ε i k - ε i (k + 1)) / (-rbar)) = -(ε i k - ε i (k + 1)) := by
        rw [mul_div_assoc', div_neg, neg_eq_iff_eq_neg, neg_neg,
          mul_div_cancel_left₀ _ hrbar_neg.ne]
      have hcalc : ε i k + rbar * Tlen = ε i (k + 1) + rbar := by
        dsimp [Tlen]; rw [mul_add, mul_one, hrr]; ring
      linarith [ht_k t_k le_rfl i, hall_gt (t_k + Tlen) (right_mem_Icc.mpr (by linarith))]
    exact ⟨t₁, ht₁.1, hupward t₁ ht₁.1 hle1⟩
private lemma forall_exists_time_sublevel_of_annular_neg {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hx_sol : IsInterconnectedForwardSol F x) (hx0 : x 0 ∈ sublevelDomain V (fun i ↦ ε i 0)) :
    ∀ k : ℕ, ∃ t_k ≥ (0 : ℝ), ∀ t ≥ t_k, x t ∈ sublevelDomain V (fun i ↦ ε i k) := fun k ↦ by
  induction k with
  | zero => exact ⟨0, le_rfl, forwardInvariant_sublevel_at hV_deriv hε_anti hdec hx_sol 0 hx0⟩
  | succ k ih =>
    obtain ⟨t_k, ht_k0, ht_k⟩ := ih
    choose t₁ _ ht₁_stay using fun i ↦ sublevel_reach_and_stay_of_annular_neg hV_deriv hV'_cont
      hV_compact hε_anti hF_cont hdec hx_sol ht_k0 i k ht_k
    have hb := fold_max_bounds (Finset.univ : Finset (Fin m)) t_k t₁
    exact ⟨Finset.univ.fold max t_k t₁, ht_k0.trans hb.1,
      fun t ht i ↦ ht₁_stay i t ((hb.2 i (Finset.mem_univ i)).trans ht)⟩
end
/-- When `ε_i` decreases strictly to `L_i` and `{V_i ≤ ε_i^0}` is compact, every solution starting
in `{∀ i, V_i(x_i) ≤ ε_i^0}` stays invariant, enters `{V_i ≤ ε_i^k}`, and tends to `{V_i ≤ L_i}`. -/
theorem interconnected_bounded_and_converge_to_limit_sublevel {L : Fin m → ℝ} (hV_deriv : ∀ i xi,
    HasFDerivAt (V i) (V' i xi) xi) (hV'_cont : ∀ i, Continuous (V' i)) (hV_compact : ∀ i,
    IsCompact {y | V i y ≤ ε i 0}) (hε_anti : ∀ i, StrictAnti (ε i)) (hε_lim : ∀ i, Tendsto (ε i)
    atTop (𝓝 (L i))) (hF_cont : ContinuousOn F (sublevelDomain V (fun i ↦ ε i 0))) (hdec : ∀ i k, ∀
    x ∈ annularDomain V ε i k, V' i (subsysProj n i x) (subsysProj n i (F x)) < 0) {x : ℝ →
    EuclideanSpace ℝ (Σ j, Fin (n j))} (hx_sol : IsInterconnectedForwardSol F x) (hx0 : x 0 ∈
    sublevelDomain V (fun i ↦ ε i 0)) : (∀ t ≥ (0 : ℝ), x t ∈ sublevelDomain V (fun i ↦ ε i 0)) ∧
    (∀ k : ℕ, ∃ t_k ≥ (0 : ℝ), ∀ t ≥ t_k, x t ∈ sublevelDomain V (fun i ↦ ε i k)) ∧ (∀ i, ∀ δ > (0
    : ℝ), ∃ T ≥ (0 : ℝ), ∀ t ≥ T, V i (subsysProj n i (x t)) < L i + δ) ∧ Tendsto (fun t ↦ infDist
    (x t) (sublevelDomain V L)) atTop (𝓝 0) := by
  have hstages := forall_exists_time_sublevel_of_annular_neg hV_deriv hV'_cont hV_compact hε_anti
    hF_cont hdec hx_sol hx0
  have hV_cont i : Continuous (V i) := continuous_iff_continuousAt.mpr fun xi ↦
    (hV_deriv i xi).continuousAt
  refine ⟨forwardInvariant_sublevel_at hV_deriv hε_anti hdec hx_sol 0 hx0, hstages, fun i δ hδ ↦ ?_,
    ?_⟩
  · obtain ⟨k, hk⟩ := ((hε_lim i).eventually (Iio_mem_nhds (lt_add_of_pos_right (L i) hδ))).exists
    obtain ⟨t_k, ht_k0, ht_k⟩ := hstages k; exact ⟨t_k, ht_k0, fun t ht ↦ (ht_k t ht i).trans_lt hk⟩
  · rw [Metric.tendsto_atTop]; intro r hr
    let S := sublevelDomain V (fun i ↦ ε i 0) ∩ {y | r ≤ infDist y (sublevelDomain V L)}
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > (0 : ℝ), ∀ y ∈ sublevelDomain V (fun i ↦ ε i 0),
        (∀ i, V i (subsysProj n i y) < L i + δ) → infDist y (sublevelDomain V L) < r := by
      rcases S.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun y hy _ ↦ by
          by_contra! hge; exact (eq_empty_iff_forall_notMem.mp hemp y) ⟨hy, hge⟩⟩
      · let gmax y := Finset.univ.fold max 0 (fun i ↦ V i (subsysProj n i y) - L i)
        have hgmax_pos y (hy : y ∈ S) : 0 < gmax y := by
          obtain ⟨i, hi⟩ : ∃ i, 0 < V i (subsysProj n i y) - L i := by
            by_contra! hle
            have h0 := infDist_zero_of_mem (show y ∈ sublevelDomain V L from fun i ↦ by
              linarith [hle i])
            have : r ≤ infDist y (sublevelDomain V L) := hy.2; linarith
          exact hi.trans_le ((fold_max_bounds Finset.univ 0
            (fun j ↦ V j (subsysProj n j y) - L j)).2 i (Finset.mem_univ i))
        have hgmax_cont : Continuous gmax := by
          dsimp [gmax]; induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simpa using continuous_const | insert a s ha ihs =>
            simp only [Finset.fold_insert ha]
            exact (((hV_cont a).comp (continuous_subsysProj n a)).sub continuous_const).max ihs
        obtain ⟨y₀, hy₀, hy₀_min⟩ := ((isCompact_sublevelDomain hV_compact).inter_right
          (isClosed_le continuous_const (continuous_infDist_pt
            (sublevelDomain V L)))).exists_isMinOn hne hgmax_cont.continuousOn
        exact ⟨gmax y₀, hgmax_pos y₀ hy₀, fun y hy hlt ↦ by
          by_contra! hge; have h1 : gmax y₀ ≤ gmax y := hy₀_min ⟨hy, hge⟩
          have h2 : gmax y < gmax y₀ := fold_max_lt (hgmax_pos y₀ hy₀) fun i _ ↦ by linarith [hlt i]
          linarith⟩
    obtain ⟨k, hk⟩ := (eventually_all.mpr fun i ↦
      (hε_lim i).eventually (Iio_mem_nhds (lt_add_of_pos_right (L i) hδ_pos))).exists
    obtain ⟨t_k, _, ht_k⟩ := hstages k; exact ⟨t_k, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg infDist_nonneg] using hδ (x t)
        (fun i ↦ (ht_k t ht i).trans ((hε_anti i).antitone (Nat.zero_le k)))
        fun i ↦ (ht_k t ht i).trans_lt (hk i)⟩
/-- Under `C¹` `V_i`, positive definiteness, compact `{x_i | V_i ≤ ε_i^0}`, `ε_i ↓ 0`, and `< 0`
Lie derivative on `annularDomain V ε i k`, `F` is asymptotically stable in `sublevelDomain`. -/
theorem interconnected_asympStable_of_annular_neg (hV_deriv : ∀ i xi, HasFDerivAt (V i) (V' i xi)
    xi) (hV'_cont : ∀ i, Continuous (V' i)) (hV0 : ∀ i, V i 0 = 0) (hV_pos : ∀ i xi, V i xi ≤ ε i 0
    → xi ≠ 0 → 0 < V i xi) (hV_compact : ∀ i, IsCompact {y | V i y ≤ ε i 0}) (hε_anti : ∀ i,
    StrictAnti (ε i)) (hε_lim : ∀ i, Tendsto (ε i) atTop (𝓝 0)) (hF_cont : ContinuousOn F
    (sublevelDomain V (fun i ↦ ε i 0))) (hdec : ∀ i k, ∀ x ∈ annularDomain V ε i k, V' i
    (subsysProj n i x) (subsysProj n i (F x)) < 0) : IsInterconnectedAsympStableIn F
    (sublevelDomain V (fun i ↦ ε i 0)) := by
  have hV_cont i : Continuous (V i) := continuous_iff_continuousAt.mpr fun xi ↦
    (hV_deriv i xi).continuousAt
  have hε_pos i k : 0 < ε i k := (antitone_ge_of_tendsto (hε_anti i).antitone (hε_lim i) (k +
    1)).trans_lt (hε_anti i (Nat.lt_succ_self k))
  refine ⟨fun r hr ↦ ?_, fun x hx_sol hx0 ↦ ?_⟩
  · let S := sublevelDomain V (fun i ↦ ε i 0) ∩ (ball 0 r)ᶜ
    obtain ⟨k, hk⟩ : ∃ k : ℕ, sublevelDomain V (fun i ↦ ε i k) ⊆ ball 0 r := by
      rcases S.eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, fun y hy ↦ by
          by_contra hnot; exact (eq_empty_iff_forall_notMem.mp hemp y) ⟨hy, hnot⟩⟩
      · have hpos_sum y (hy : y ∈ S) : 0 < ∑ i : Fin m, V i (subsysProj n i y) := by
          obtain ⟨i₀, hi₀⟩ : ∃ i, subsysProj n i y ≠ 0 := by
            by_contra! hall
            exact hy.2 (((eq_zero_iff_forall_subsysProj n y).mpr hall) ▸ mem_ball_self hr)
          have hnn i : 0 ≤ V i (subsysProj n i y) := (eq_or_ne (subsysProj n i y) 0).elim
            (fun h ↦ by rw [h, hV0 i]) (fun h ↦ (hV_pos i _ (hy.1 i) h).le)
          exact lt_of_lt_of_le (hV_pos i₀ _ (hy.1 i₀) hi₀)
            (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i₀))
        obtain ⟨y₀, hy₀, hy₀_min⟩ := ((isCompact_sublevelDomain hV_compact).inter_right
          isOpen_ball.isClosed_compl).exists_isMinOn hne (continuous_finset_sum_priv Finset.univ _
            fun a _ ↦ (hV_cont a).comp (continuous_subsysProj n a)).continuousOn
        have hsum_tend : Tendsto (fun k ↦ ∑ i : Fin m, ε i k) atTop (𝓝 0) := by
          classical
          rw [show (0 : ℝ) = ∑ _i : Fin m, (0 : ℝ) by simp]
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hε_lim a).add ih
        obtain ⟨k, hk⟩ := (hsum_tend.eventually (Iio_mem_nhds (hpos_sum y₀ hy₀))).exists
        exact ⟨k, fun y hy ↦ by
          by_contra hnot
          have h1 : ∑ i, V i (subsysProj n i y₀) ≤ ∑ i, V i (subsysProj n i y) :=
            hy₀_min ⟨fun i ↦ (hy i).trans ((hε_anti i).antitone (Nat.zero_le k)), hnot⟩
          have h2 : ∑ i, V i (subsysProj n i y) ≤ ∑ i, ε i k := Finset.sum_le_sum fun i _ ↦ hy i
          linarith⟩
    have hev0 : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Σ j, Fin (n j))),
        ∀ i, V i (subsysProj n i x) ≤ ε i k := eventually_all.mpr fun i ↦
      ((hV_cont i).comp (continuous_subsysProj n i)).continuousAt.eventually
        (Iic_mem_nhds (by simpa [hV0 i] using hε_pos i k))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev0
    exact ⟨δ, hδ_pos, fun x hx_sol _ hx0_norm t ht ↦ by
      simpa [dist_zero_right] using mem_ball.mp (hk (forwardInvariant_sublevel_at hV_deriv
        hε_anti hdec hx_sol k (hδ (by simpa [dist_zero_right] using hx0_norm)) t ht))⟩
  · have hres := interconnected_bounded_and_converge_to_limit_sublevel hV_deriv hV'_cont
      hV_compact hε_anti hε_lim hF_cont hdec hx_sol hx0
    refine (tendsto_total_zero_iff_forall_subsysProj x).mpr fun i ↦
      tendsto_subsys_zero_of_tendsto_lyap_of_eventually_le (hV_cont i).continuousOn (hV_pos i)
        (hV_compact i) (eventually_atTop.mpr ⟨0, fun t ht ↦ hres.1 t ht i⟩) ?_
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨T, hT0, hT⟩ := hres.2.2.1 i δ hδ
    exact ⟨T, fun t ht ↦ by
      have hge0 : 0 ≤ V i (subsysProj n i (x t)) := (eq_or_ne (subsysProj n i (x t)) 0).elim
        (fun h ↦ by rw [h, hV0 i]) (fun h ↦ (hV_pos i _ (hres.1 t (hT0.trans ht) i) h).le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hge0]; linarith [hT t ht]⟩
end
section
variable {m : ℕ} {n : Fin m → ℕ} {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
  {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
  {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {ε : Fin m → ℕ → ℝ}
/-- **Global forward ODE existence inside compact forward-invariant `sublevelDomain`**. -/
theorem exists_forwardSol_in_sublevelDomain (hV_compact : ∀ i, IsCompact {y : EuclideanSpace ℝ (Fin
    (n i)) | eval y (V i) ≤ ε i 0}) (hε_anti : ∀ i, StrictAnti (ε i)) (hdec : ∀ i k, ∀ x ∈
    annularDomain (fun j y ↦ eval y (V j)) ε i k, eval x (subsysLieDeriv V f g i) < 0) {x₀ :
    EuclideanSpace ℝ (Σ j, Fin (n j))} (hx₀ : x₀ ∈ sublevelDomain (fun j y ↦ eval y (V j)) (fun j ↦
    ε j 0)) : ∃ x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j)), x 0 = x₀ ∧ IsInterconnectedForwardSol
    (fullInterconnectedEval f g) x ∧ ∀ t ≥ (0 : ℝ), x t ∈ sublevelDomain (fun j y ↦ eval y (V j))
    (fun j ↦ ε j 0) := by
  let VFun : ∀ i, EuclideanSpace ℝ (Fin (n i)) → ℝ := fun i y ↦ eval y (V i)
  obtain ⟨R, hR_pos, hK0_sub⟩ : ∃ R > (0 : ℝ), sublevelDomain VFun (fun j ↦ ε j 0) ⊆ ball 0 R := by
    obtain ⟨M, hM⟩ := (isCompact_sublevelDomain hV_compact).isBounded.exists_norm_le
    exact ⟨max M 0 + 1, by positivity, fun y hy ↦ by
      rw [mem_ball, dist_zero_right]; exact lt_of_le_of_lt ((hM y hy).trans (le_max_left _ _))
        (lt_add_one _)⟩
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall_fullInterconnectedEval f g R
  let Fext := fullInterconnectedEval f g ∘ TauCeti.centeredRadialRetraction 0 R
  have hFext_lip : LipschitzWith (L * 2) Fext := hL.comp_centeredRadialRetraction hR_pos.le
  let x t := ODE.globalSolution Fext hFext_lip x₀ t
  have hx_sol_ext : IsInterconnectedForwardSol Fext x := ⟨((ODE.continuous_globalSolution Fext
    hFext_lip).comp (continuous_id.prodMk continuous_const)).continuousOn, fun t _ ↦
    (ODE.hasDerivAt_globalSolution Fext hFext_lip x₀ t).hasDerivWithinAt⟩
  have hx_in_K0 : ∀ t ≥ (0 : ℝ), x t ∈ sublevelDomain VFun (fun j ↦ ε j 0) := fun t ht i ↦
    coupled_sublevel_forwardInvariant (h := fun j s ↦ VFun j (subsysProj n j (x s))) (a := fun j ↦
    ε j 0) (a₀ := 0) (fun j ↦ (((MvPolynomial.continuous_eval (V j)).comp
      (EuclideanSpace.equiv (Fin (n j)) ℝ).continuous).comp
        (continuous_subsysProj n j)).comp_continuousOn hx_sol_ext.1)
      (by simpa [x, ODE.globalSolution_zero] using hx₀) (fun j s hs hall heq ↦ by
        have heq' : eval (subsysProj n j (x s)) (V j) = ε j 0 := heq
        have hlt := hdec j 0 (x s) ⟨by
          change ε j (0 + 1) ≤ eval (subsysProj n j (x s)) (V j); rw [heq']
          exact (hε_anti j (Nat.zero_lt_one)).le, heq'.le, fun l _ ↦ hall l⟩
        rw [eval_subsysLieDeriv] at hlt
        refine ⟨_, hlt, eval_fullInterconnectedField_derivWithin V f g ?_ j⟩
        have hxF : Fext (x s) = fullInterconnectedEval f g (x s) := by
          dsimp [Fext]; rw [TauCeti.centeredRadialRetraction_of_mem_closedBall
            (ball_subset_closedBall (hK0_sub hall))]
        rw [← hxF]; exact (hx_sol_ext.2 s hs).mono (Ici_subset_Ici.mpr hs)) t ht i
  refine ⟨x, ODE.globalSolution_zero Fext hFext_lip x₀, ⟨hx_sol_ext.1, fun t ht ↦ ?_⟩, hx_in_K0⟩
  have hxF : Fext (x t) = fullInterconnectedEval f g (x t) := by
    dsimp [Fext]; rw [TauCeti.centeredRadialRetraction_of_mem_closedBall
      (ball_subset_closedBall (hK0_sub (hx_in_K0 t ht)))]
  rw [← hxF]; exact hx_sol_ext.2 t ht
/-- Vector Lyapunov asymptotic stability specialized to polynomial interconnected systems. -/
theorem interconnected_poly_asympStable_of_annular_neg (hV0 : ∀ i, eval (0 : Fin (n i) → ℝ) (V i) =
    0) (hV_pos : ∀ i (xi : EuclideanSpace ℝ (Fin (n i))), eval xi (V i) ≤ ε i 0 → xi ≠ 0 → 0 < eval
    xi (V i)) (hV_compact : ∀ i, IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval y (V i) ≤ ε i
    0}) (hε_anti : ∀ i, StrictAnti (ε i)) (hε_lim : ∀ i, Tendsto (ε i) atTop (𝓝 0)) (hdec : ∀ i k,
    ∀ x ∈ annularDomain (fun j y ↦ eval y (V j)) ε i k, eval x (subsysLieDeriv V f g i) < 0) :
    IsInterconnectedAsympStableIn (fullInterconnectedEval f g) (sublevelDomain (fun j y ↦ eval y (V
    j)) (fun j ↦ ε j 0)) := by
  have hV'_cont i : Continuous (fun xi : EuclideanSpace ℝ (Fin (n i)) ↦ fderiv ℝ (fun y :
      EuclideanSpace ℝ (Fin (n i)) ↦ eval y (V i)) xi) := by
    rw [show (fun xi : EuclideanSpace ℝ (Fin (n i)) ↦ fderiv ℝ (fun y :
        EuclideanSpace ℝ (Fin (n i)) ↦ eval y (V i)) xi) = fun xi : EuclideanSpace ℝ (Fin (n i)) ↦
        (∑ k, eval (xi : Fin (n i) → ℝ) (pderiv k (V i)) • (ContinuousLinearMap.proj k :
          (Fin (n i) → ℝ) →L[ℝ] ℝ)).comp
          (EuclideanSpace.equiv (Fin (n i)) ℝ).toContinuousLinearMap by
      ext xi v; rw [MvPolynomial.fderiv_eval_euclidean_apply]
      simp [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]]
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (n i))) (Fin (n i) → ℝ) ℝ).flip
      (EuclideanSpace.equiv (Fin (n i)) ℝ).toContinuousLinearMap |>.continuous).comp
      (continuous_finset_sum_priv Finset.univ _ fun k _ ↦ ((MvPolynomial.continuous_eval _).comp
        (EuclideanSpace.equiv (Fin (n i)) ℝ).continuous).smul continuous_const)
  refine interconnected_asympStable_of_annular_neg
    (fun i xi ↦ hasFDerivAt_mvPolynomial_eval_euclidean (V i) xi) hV'_cont (fun i ↦ by
      simpa using hV0 i) hV_pos hV_compact hε_anti hε_lim
    (continuous_fullInterconnectedEval f g).continuousOn fun i k x hx ↦ ?_
  have hlt := hdec i k x hx; rw [eval_subsysLieDeriv] at hlt
  rw [MvPolynomial.fderiv_eval_euclidean_apply]; simpa [fullInterconnectedEval_apply] using hlt
end
end StabilityUnderInteractions
/-! ### 4. Local SOS Reduction and Iterative Feasibility Persistence -/
section SOSReduction
open AddSubmonoid (isQuadraticModule_iff quadraticModuleClosure_le_iff subset_quadraticModuleClosure
  isArchimedeanQuadraticModule_iff_forall_X_sq isQuadraticModule_quadraticModuleClosure)
open MvPolynomial (mem_basicClosedSet_iff eval_C eval_rename rename_C rename_X eval₂Hom_X' eval_X
  basicClosedSet_quadraticModuleClosure mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
  continuous_eval)
section
variable {m : ℕ} {n : Fin m → ℕ}
/-- Local neighbor variable type `Σ j : {j // j ∈ N i}, Fin (n j)` (`∑ j ∈ N i, n j`). -/
abbrev LocalVars (n : Fin m → ℕ) (N : Fin m → Finset (Fin m)) (i : Fin m) :=
  Σ j : {j : Fin m // j ∈ N i}, Fin (n j.1)
/-- Cardinality of `LocalVars n N i` matches `\bar{n}_i = ∑_{j ∈ N_i} n_j`. -/
theorem card_localVars (n : Fin m → ℕ) (N : Fin m → Finset (Fin m)) (i : Fin m) :
    Fintype.card (LocalVars n N i) = ∑ j ∈ N i, n j := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact Finset.sum_attach (N i) n
/-- Lift a subsystem polynomial `p` on `Fin (n j)` (`j ∈ N i`) to `LocalVars n N i`. -/
noncomputable def localSubsysPoly (N : Fin m → Finset (Fin m)) (i j : Fin m) (hj : j ∈ N i)
    (p : MvPolynomial (Fin (n j)) ℝ) : MvPolynomial (LocalVars n N i) ℝ :=
  rename (fun r ↦ ⟨⟨j, hj⟩, r⟩) p
/-- Restrict any polynomial on the full state space to `LocalVars n N i`. -/
noncomputable def restrictToLocal (N : Fin m → Finset (Fin m)) (i : Fin m) :
    MvPolynomial (Σ j, Fin (n j)) ℝ →+* MvPolynomial (LocalVars n N i) ℝ :=
  let _ := Classical.decEq (Fin m)
  MvPolynomial.eval₂Hom C (fun v ↦ if hv : v.1 ∈ N i then X ⟨⟨v.1, hv⟩, v.2⟩ else 0)
section
variable (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
  (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
  (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (N : Fin m → Finset (Fin m))
/-- Local neighbor-variable representation of the subsystem Lie derivative `∇V_i^T (f_i + g_i)`. -/
noncomputable def localSubsysLieDeriv (i : Fin m) : MvPolynomial (LocalVars n N i) ℝ :=
  restrictToLocal N i (subsysLieDeriv V f g i)
/-- Projection from a global point `x` to `LocalVars n N i → ℝ`. -/
def localProj (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    LocalVars n N i → ℝ := fun v ↦ x ⟨v.1.1, v.2⟩
/-- Zero-padded extension of a local valuation `y : LocalVars n N i → ℝ` to `EuclideanSpace`. -/
noncomputable def localZeroExtend (i : Fin m) (y : LocalVars n N i → ℝ) :
    EuclideanSpace ℝ (Σ j, Fin (n j)) :=
  let _ := Classical.decEq (Fin m)
  WithLp.toLp 2 (fun ⟨j, r⟩ ↦ if hj : j ∈ N i then y ⟨⟨j, hj⟩, r⟩ else 0)
/-- Evaluation of `localSubsysPoly N i j hj p` at `localProj N i x`. -/
@[simp, grind =] theorem eval_localSubsysPoly_localProj (i j : Fin m) (hj : j ∈ N i)
    (p : MvPolynomial (Fin (n j)) ℝ) (x : EuclideanSpace ℝ (Σ l, Fin (n l))) :
    eval (localProj N i x) (localSubsysPoly N i j hj p) = eval (subsysProj n j x) p := by
  rw [localSubsysPoly, eval_rename]; rfl
/-- Subsystem-local SOS feasibility condition on the neighbor annular domain. -/
def condAsymptoticSOS {i : Fin m} (hi : i ∈ N i) (ε_next : ℝ) (ε_cur : Fin m → ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial (LocalVars n N i) ℝ)
    (σ : {j : Fin m // j ∈ N i} → MvPolynomial (LocalVars n N i) ℝ), IsSumSq σ₀ ∧
    (∀ j, IsSumSq (σ j)) ∧ IsSumSq (-localSubsysLieDeriv V f g N i -
      σ₀ * (localSubsysPoly N i i hi (V i) - C ε_next) - ∑ j : {j : Fin m // j ∈ N i},
        σ j * (C (ε_cur j.1) - localSubsysPoly N i j.1 j.2 (V j.1)))
/-- Strict-margin variant of `condAsymptoticSOS` requiring a positive margin `δ > 0`. -/
def condAsymptoticSOSWithMargin {i : Fin m} (hi : i ∈ N i) (ε_next : ℝ) (ε_cur : Fin m → ℝ)
    (δ : ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial (LocalVars n N i) ℝ)
    (σ : {j : Fin m // j ∈ N i} → MvPolynomial (LocalVars n N i) ℝ), IsSumSq σ₀ ∧
    (∀ j, IsSumSq (σ j)) ∧ IsSumSq (-localSubsysLieDeriv V f g N i - C δ -
      σ₀ * (localSubsysPoly N i i hi (V i) - C ε_next) - ∑ j : {j : Fin m // j ∈ N i},
        σ j * (C (ε_cur j.1) - localSubsysPoly N i j.1 j.2 (V j.1)))
/-- Local generator polynomials cutting out the neighbor annular domain. -/
noncomputable def localAnnularGens {i : Fin m} (hi : i ∈ N i) (ε_next : ℝ) (ε_cur : Fin m → ℝ) :
    Set (MvPolynomial (LocalVars n N i) ℝ) :=
  insert (localSubsysPoly N i i hi (V i) - C ε_next) (range fun j : {j : Fin m // j ∈ N i} ↦
    C (ε_cur j.1) - localSubsysPoly N i j.1 j.2 (V j.1))
end
/-- Characterization of `MvPolynomial.basicClosedSet (localAnnularGens ...)`. -/
@[grind =] theorem mem_basicClosedSet_localAnnularGens_iff {V : ∀ i, MvPolynomial (Fin (n i))
    ℝ} {N : Fin m → Finset (Fin m)} {i : Fin m} {hi : i ∈ N i} {ε_next : ℝ} {ε_cur : Fin m → ℝ} {y
    : LocalVars n N i → ℝ} : y ∈ basicClosedSet (localAnnularGens V N hi ε_next ε_cur) ↔ ε_next ≤
    eval y (localSubsysPoly N i i hi (V i)) ∧ ∀ j : {j : Fin m // j ∈ N i}, eval y (localSubsysPoly
    N i j.1 j.2 (V j.1)) ≤ ε_cur j.1 := by
  simp only [mem_basicClosedSet_iff, localAnnularGens, mem_insert_iff, mem_range,
    forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff, map_sub, eval_C, sub_nonneg]
private lemma mem_quadraticModuleClosure_localAnnularGens_iff {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {N : Fin m → Finset (Fin m)} {i : Fin m} (hi : i ∈ N i) {ε_next : ℝ} {ε_cur : Fin m → ℝ} (P :
    MvPolynomial (LocalVars n N i) ℝ) : P ∈ quadraticModuleClosure (localAnnularGens V N hi ε_next
    ε_cur) ↔ ∃ (σ₀ : MvPolynomial (LocalVars n N i) ℝ) (σ : {j : Fin m // j ∈ N i} → MvPolynomial
    (LocalVars n N i) ℝ), IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧ IsSumSq (P - σ₀ * (localSubsysPoly N
    i i hi (V i) - C ε_next) - ∑ j : {j : Fin m // j ∈ N i}, σ j * (C (ε_cur j.1) - localSubsysPoly
    N i j.1 j.2 (V j.1))) := by
  classical
  let g₀ := localSubsysPoly N i i hi (V i) - C ε_next
  let g_j (j : {j : Fin m // j ∈ N i}) := C (ε_cur j.1) - localSubsysPoly N i j.1 j.2 (V j.1)
  let M_rep : AddSubmonoid (MvPolynomial (LocalVars n N i) ℝ) :=
    { carrier := {Q | ∃ s σ₀ σ, IsSumSq s ∧ IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧
        Q = s + σ₀ * g₀ + ∑ j, σ j * g_j j}
      zero_mem' := ⟨0, 0, fun _ ↦ 0, .zero, .zero, fun _ ↦ .zero, by simp⟩
      add_mem' := fun ⟨sA, σ₀A, σA, hsA, h0A, hA, hEqA⟩ ⟨sB, σ₀B, σB, hsB, h0B, hB, hEqB⟩ ↦
        ⟨sA + sB, σ₀A + σ₀B, fun j ↦ σA j + σB j, hsA.add hsB, h0A.add h0B,
          fun j ↦ (hA j).add (hB j), by
            rw [hEqA, hEqB, show sA + σ₀A * g₀ + ∑ j, σA j * g_j j + (sB + σ₀B * g₀ + ∑ j, σB j *
              g_j j) = (sA + sB) + (σ₀A + σ₀B) * g₀ + (∑ j, σA j * g_j j + ∑ j, σB j * g_j j) by
              ring, ← Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring⟩ }
  have hM_qm : M_rep.IsQuadraticModule := isQuadraticModule_iff.mpr
    ⟨⟨1, 0, fun _ ↦ 0, .one, .zero, fun _ ↦ .zero, by simp⟩, fun a _ ⟨s, σ₀, σ, hs, h0, hj, hEq⟩ ↦
      ⟨a ^ 2 * s, a ^ 2 * σ₀, fun j ↦ a ^ 2 * σ j, (IsSquare.sq a).isSumSq.mul hs,
        (IsSquare.sq a).isSumSq.mul h0, fun j ↦ (IsSquare.sq a).isSumSq.mul (hj j), by
          rw [hEq, mul_add, mul_add, Finset.mul_sum]; congr 1
          exacts [by ring, Finset.sum_congr rfl fun j _ ↦ by ring]⟩⟩
  have hqm := isQuadraticModule_quadraticModuleClosure (localAnnularGens V N hi ε_next ε_cur)
  have hmul {a b : MvPolynomial (LocalVars n N i) ℝ} (ha : IsSumSq a)
      (hb : b ∈ quadraticModuleClosure (localAnnularGens V N hi ε_next ε_cur)) :
      a * b ∈ quadraticModuleClosure (localAnnularGens V N hi ε_next ε_cur) := by
    induction ha with | zero => simp | @sq_add u _ _ ih =>
      rw [add_mul, ← sq]; exact AddSubmonoid.add_mem _ (hqm.sq_mul_mem u hb) ih
  refine ⟨fun hP ↦ ?_, fun ⟨σ₀, σ, h0, hj, hs⟩ ↦ ?_⟩
  · obtain ⟨s, σ₀, σ, hs, h0, hj, hEq⟩ := (quadraticModuleClosure_le_iff hM_qm).mpr (by
      rintro p (rfl | ⟨j, rfl⟩)
      · exact ⟨0, 1, fun _ ↦ 0, .zero, .one, fun _ ↦ .zero, by simp [g₀]⟩
      · exact ⟨0, 0, fun j' ↦ if j' = j then 1 else 0, .zero, .zero, fun j' ↦ by
          by_cases hjj : j' = j <;> simp [hjj, IsSumSq.one, IsSumSq.zero], by dsimp [g_j]; simp⟩) hP
    exact ⟨σ₀, σ, h0, hj, by rwa [show P - σ₀ * g₀ - ∑ j, σ j * g_j j = s by rw [hEq]; ring]⟩
  · rw [show P = (P - σ₀ * g₀ - ∑ j, σ j * g_j j) + σ₀ * g₀ + ∑ j, σ j * g_j j by ring]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (hqm.mem_of_isSumSq hs) (hmul h0
      (subset_quadraticModuleClosure _ (Or.inl rfl)))) (sum_mem fun j _ ↦ hmul (hj j)
        (subset_quadraticModuleClosure _ (Or.inr ⟨j, rfl⟩)))
/-- Local Archimedean compactness certificates lift to `localAnnularGens`. -/
theorem isArchimedean_localAnnularGens_of_subsys_certs {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    (N : Fin m → Finset (Fin m)) {i : Fin m} (hi : i ∈ N i) (ε_next : ℝ) (ε_cur : Fin m → ℝ)
    (hcert : ∀ j : {j : Fin m // j ∈ N i},
      (quadraticModuleClosure {C (ε_cur j.1) - V j.1}).IsArchimedeanQuadraticModule) :
    (quadraticModuleClosure (localAnnularGens V N hi ε_next ε_cur)).IsArchimedeanQuadraticModule :=
  isArchimedeanQuadraticModule_iff_forall_X_sq.mpr ⟨isQuadraticModule_quadraticModuleClosure _,
    fun ⟨j, r⟩ ↦ by
      obtain ⟨B, hB⟩ := (isArchimedeanQuadraticModule_iff_forall_X_sq.mp (hcert j)).2 r
      let Q := quadraticModuleClosure (localAnnularGens V N hi ε_next ε_cur)
      let φ : MvPolynomial (Fin (n j.1)) ℝ →+* MvPolynomial (LocalVars n N i) ℝ :=
        (rename (fun s ↦ (⟨j, s⟩ : LocalVars n N i))).toRingHom
      have hM_loc : (Q.comap φ.toAddMonoidHom).IsQuadraticModule := isQuadraticModule_iff.mpr
        ⟨show φ 1 ∈ Q by rw [map_one]; exact (isQuadraticModule_quadraticModuleClosure _).one_mem,
          fun a p hp ↦ show φ (a ^ 2 * p) ∈ Q by
            rw [map_mul, map_pow]
            exact (isQuadraticModule_quadraticModuleClosure _).sq_mul_mem _ hp⟩
      exact ⟨B, by simpa [φ, map_sub, map_natCast, map_pow, rename_X] using
        (quadraticModuleClosure_le_iff hM_loc).mpr (singleton_subset_iff.mpr (show φ _ ∈ Q by
          simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, rename_C]
          exact subset_quadraticModuleClosure _ (Or.inr ⟨j, rfl⟩))) hB⟩⟩
section
variable {V : ∀ i, MvPolynomial (Fin (n i)) ℝ} {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
  {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
/-- Under `HasNeighborScope g N`, evaluating `localSubsysLieDeriv` at `localProj N i x` recovers
`MvPolynomial.eval x (subsysLieDeriv V f g i)`. -/
@[grind =] theorem eval_localSubsysLieDeriv_localProj (hN : HasNeighborScope g N)
    (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    eval (localProj N i x) (localSubsysLieDeriv V f g N i) = eval x (subsysLieDeriv V f g i) := by
  have hval (p : MvPolynomial (Σ j, Fin (n j)) ℝ) : eval (localProj N i x)
      (restrictToLocal N i p) = eval (fun v ↦ if v.1 ∈ N i then x v else 0) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [restrictToLocal] | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a v ha =>
      rw [map_mul, map_mul, map_mul, ha]; congr 1; dsimp only [restrictToLocal]
      simp only [eval₂Hom_X', eval_X]; split_ifs <;> simp [localProj]
  rw [localSubsysLieDeriv, hval, subsysLieDeriv_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_mul, map_mul, map_add, map_add]
  have hr q : eval (fun v ↦ if v.1 ∈ N i then x v else 0) (rename (Sigma.mk i) q) =
      eval (x : _ → ℝ) (rename (Sigma.mk i) q) := by
    rw [eval_rename, eval_rename]; exact congrArg (fun φ ↦ eval φ q) (funext fun s ↦ by
      simp [(hN i).1])
  rw [hr, hr, eval_eq_of_eq_on_vars (g i k) (x := fun v ↦ if v.1 ∈ N i then x v else 0) (y := x)
    fun v hv ↦ by simp [(hN i).2 k v hv]]
/-- `condAsymptoticSOS` iff `-localSubsysLieDeriv` lies in `quadraticModuleClosure`. -/
theorem condAsymptoticSOS_iff_mem_quadraticModuleClosure {i : Fin m} (hi : i ∈ N i) {ε_next : ℝ}
    {ε_cur : Fin m → ℝ} : condAsymptoticSOS V f g N hi ε_next ε_cur ↔ (-localSubsysLieDeriv V f g N
    i) ∈ quadraticModuleClosure (localAnnularGens V N hi ε_next ε_cur) :=
  (mem_quadraticModuleClosure_localAnnularGens_iff hi (-localSubsysLieDeriv V f g N i)).symm
/-- `condAsymptoticSOSWithMargin` iff `-localSubsysLieDeriv - C δ` lies in `quadraticModuleClosure`.
-/
theorem condAsymptoticSOSWithMargin_iff_mem_quadraticModuleClosure {i : Fin m} (hi : i ∈ N i)
    {ε_next : ℝ} {ε_cur : Fin m → ℝ} {δ : ℝ} : condAsymptoticSOSWithMargin V f g N hi ε_next ε_cur
    δ ↔ (-localSubsysLieDeriv V f g N i - C δ) ∈ quadraticModuleClosure (localAnnularGens V N hi
    ε_next ε_cur) :=
  (mem_quadraticModuleClosure_localAnnularGens_iff hi (-localSubsysLieDeriv V f g N i - C δ)).symm
private lemma mem_basicClosedSet_localAnnularGens_of_bounds {i : Fin m} (hi : i ∈ N i) {ε_next : ℝ}
    {ε_cur : Fin m → ℝ} {x : EuclideanSpace ℝ (Σ j, Fin (n j))} (hx_lo : ε_next ≤ eval (subsysProj
    n i x) (V i)) (hx_hi : ∀ j ∈ N i, eval (subsysProj n j x) (V j) ≤ ε_cur j) : localProj N i x ∈
    basicClosedSet (quadraticModuleClosure (localAnnularGens V N hi ε_next ε_cur) : Set
    (MvPolynomial (LocalVars n N i) ℝ)) := by
  rw [basicClosedSet_quadraticModuleClosure, mem_basicClosedSet_localAnnularGens_iff]
  exact ⟨by simpa using hx_lo, fun j ↦ by simpa using hx_hi j.1 j.2⟩
/-- Soundness of non-strict `condAsymptoticSOS`. -/
theorem subsysLieDeriv_nonpos_of_condAsymptoticSOS (hN : HasNeighborScope g N) {i : Fin m} (hi : i
    ∈ N i) {ε_next : ℝ} {ε_cur : Fin m → ℝ} (hsos : condAsymptoticSOS V f g N hi ε_next ε_cur) {x :
    EuclideanSpace ℝ (Σ j, Fin (n j))} (hx_lo : ε_next ≤ eval (subsysProj n i x) (V i)) (hx_hi : ∀
    j ∈ N i, eval (subsysProj n j x) (V j) ≤ ε_cur j) : eval x (subsysLieDeriv V f g i) ≤ 0 := by
  have := mem_basicClosedSet_localAnnularGens_of_bounds (V := V) hi hx_lo hx_hi
    (-localSubsysLieDeriv V f g N i) ((condAsymptoticSOS_iff_mem_quadraticModuleClosure hi).mp hsos)
  rw [map_neg, eval_localSubsysLieDeriv_localProj hN] at this; linarith
/-- Soundness of strict-margin `condAsymptoticSOSWithMargin` (`δ > 0`). -/
theorem subsysLieDeriv_neg_of_condAsymptoticSOSWithMargin (hN : HasNeighborScope g N) {i : Fin m}
    (hi : i ∈ N i) {ε_next : ℝ} {ε_cur : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ) (hsos :
    condAsymptoticSOSWithMargin V f g N hi ε_next ε_cur δ) {x : EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hx_lo : ε_next ≤ eval (subsysProj n i x) (V i)) (hx_hi : ∀ j ∈ N i, eval (subsysProj n j x) (V
    j) ≤ ε_cur j) : eval x (subsysLieDeriv V f g i) < 0 := by
  have := mem_basicClosedSet_localAnnularGens_of_bounds (V := V) hi hx_lo hx_hi
    (-localSubsysLieDeriv V f g N i - C δ)
    ((condAsymptoticSOSWithMargin_iff_mem_quadraticModuleClosure hi).mp hsos)
  rw [map_sub, map_neg, eval_C, eval_localSubsysLieDeriv_localProj hN] at this; linarith
/-- Dropping a nonnegative margin from `condAsymptoticSOSWithMargin` yields `condAsymptoticSOS`. -/
theorem condAsymptoticSOS_of_condAsymptoticSOSWithMargin {i : Fin m} (hi : i ∈ N i) {ε_next : ℝ}
    {ε_cur : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hsos : condAsymptoticSOSWithMargin V f g N hi ε_next
    ε_cur δ) : condAsymptoticSOS V f g N hi ε_next ε_cur := by
  rw [condAsymptoticSOS_iff_mem_quadraticModuleClosure, show -localSubsysLieDeriv V f g N i =
    (-localSubsysLieDeriv V f g N i - C δ) + C δ by ring]
  exact AddSubmonoid.add_mem _
    ((condAsymptoticSOSWithMargin_iff_mem_quadraticModuleClosure hi).mp hsos)
    ((show (C δ : MvPolynomial (LocalVars n N i) ℝ) = C (Real.sqrt δ) ^ 2 by
      rw [← map_pow, Real.sq_sqrt hδ]) ▸ (isQuadraticModule_quadraticModuleClosure _).sq_mem _)
/-- Putinar Positivstellensatz equivalence for `condAsymptoticSOSWithMargin` and strict decrease. -/
theorem condAsymptoticSOSWithMargin_iff_of_isArchimedean (hN : HasNeighborScope g N) {i : Fin m}
    (hi : i ∈ N i) {ε_next : ℝ} {ε_cur : Fin m → ℝ} (hV0 : ∀ j, eval (0 : Fin (n j) → ℝ) (V j) = 0)
    (hε_nonneg : ∀ j, 0 ≤ ε_cur j) (hArch : (quadraticModuleClosure (localAnnularGens V N hi ε_next
    ε_cur)).IsArchimedeanQuadraticModule) : (∃ δ > (0 : ℝ), condAsymptoticSOSWithMargin V f g N hi
    ε_next ε_cur δ) ↔ (∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)), ε_next ≤ eval (subsysProj n i x) (V
    i) → (∀ j, eval (subsysProj n j x) (V j) ≤ ε_cur j) → eval x (subsysLieDeriv V f g i) < 0) := by
  classical
  refine ⟨fun ⟨δ, hδ, hsos⟩ x hx_lo hx_hi ↦ subsysLieDeriv_neg_of_condAsymptoticSOSWithMargin hN hi
    hδ hsos hx_lo fun j _ ↦ hx_hi j, fun hneg ↦ ?_⟩
  let Kloc := basicClosedSet (quadraticModuleClosure
    (localAnnularGens V N hi ε_next ε_cur) : Set (MvPolynomial (LocalVars n N i) ℝ))
  have hext y (hy : y ∈ Kloc) : 0 < eval y (-localSubsysLieDeriv V f g N i) := by
    rw [show Kloc = basicClosedSet _ from rfl, basicClosedSet_quadraticModuleClosure,
      mem_basicClosedSet_localAnnularGens_iff] at hy
    let x := localZeroExtend N i y
    have hp j (hj : j ∈ N i) : (subsysProj n j x : Fin (n j) → ℝ) = fun r ↦ y ⟨⟨j, hj⟩, r⟩ :=
      funext fun r ↦ by simp [x, localZeroExtend, hj]
    have hhi j : eval (subsysProj n j x) (V j) ≤ ε_cur j := by
      by_cases hj : j ∈ N i
      · have hyj := hy.2 ⟨j, hj⟩; rw [localSubsysPoly, eval_rename] at hyj; rwa [hp j hj]
      · have h0 : subsysProj n j x = 0 := by ext r; simp [x, localZeroExtend, hj]
        rw [h0]; change eval (0 : Fin (n j) → ℝ) (V j) ≤ ε_cur j; rw [hV0 j]; exact hε_nonneg j
    have hl : localProj N i x = y := by ext ⟨⟨j, hj⟩, r⟩; simp [localProj, x, localZeroExtend, hj]
    rw [map_neg, ← hl, eval_localSubsysLieDeriv_localProj hN]
    linarith [hneg x (by have := hy.1; rw [localSubsysPoly, eval_rename] at this; rwa [hp i hi])
      hhi]
  rcases Kloc.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, ?_⟩; rw [condAsymptoticSOSWithMargin_iff_mem_quadraticModuleClosure]
    exact mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun y hy ↦
      False.elim ((eq_empty_iff_forall_notMem.mp hemp y) hy)
  · obtain ⟨y₀, hy₀, hy₀_min⟩ := hArch.isCompact_basicClosedSet.exists_isMinOn hne
      (continuous_eval (-localSubsysLieDeriv V f g N i)).continuousOn
    refine ⟨eval y₀ (-localSubsysLieDeriv V f g N i) / 2, half_pos (hext y₀ hy₀), ?_⟩
    rw [condAsymptoticSOSWithMargin_iff_mem_quadraticModuleClosure]
    exact mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun y hy ↦ by
      have : eval y₀ (-localSubsysLieDeriv V f g N i) ≤ eval y (-localSubsysLieDeriv V f g N i) :=
        hy₀_min hy
      rw [map_sub, eval_C]; linarith [hext y₀ hy₀]
/-- Under Archimedeanness, strict decrease implies non-strict `condAsymptoticSOS`. -/
theorem condAsymptoticSOS_of_forall_neg_of_isArchimedean (hN : HasNeighborScope g N) {i : Fin m}
    (hi : i ∈ N i) {ε_next : ℝ} {ε_cur : Fin m → ℝ} (hV0 : ∀ j, eval (0 : Fin (n j) → ℝ) (V j) = 0)
    (hε_nonneg : ∀ j, 0 ≤ ε_cur j) (hArch : (quadraticModuleClosure (localAnnularGens V N hi ε_next
    ε_cur)).IsArchimedeanQuadraticModule) (hneg : ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)), ε_next ≤
    eval (subsysProj n i x) (V i) → (∀ j, eval (subsysProj n j x) (V j) ≤ ε_cur j) → eval x
    (subsysLieDeriv V f g i) < 0) : condAsymptoticSOS V f g N hi ε_next ε_cur := by
  obtain ⟨δ, hδ, hsos⟩ :=
    (condAsymptoticSOSWithMargin_iff_of_isArchimedean hN hi hV0 hε_nonneg hArch).mpr hneg
  exact condAsymptoticSOS_of_condAsymptoticSOSWithMargin hi hδ.le hsos
/-- One-step feasibility persistence of `condAsymptoticSOS` under shrinking upper bounds. -/
theorem condAsymptoticSOS_step_feasible {i : Fin m} (hi : i ∈ N i) {ε_cur ε_prev : Fin m → ℝ}
    (hprev : condAsymptoticSOS V f g N hi (ε_cur i) ε_prev)
    (hmono : ∀ j ∈ N i, ε_cur j ≤ ε_prev j) : condAsymptoticSOS V f g N hi (ε_cur i) ε_cur := by
  rw [condAsymptoticSOS_iff_mem_quadraticModuleClosure] at hprev ⊢
  have hqm := isQuadraticModule_quadraticModuleClosure (localAnnularGens V N hi (ε_cur i) ε_cur)
  refine (quadraticModuleClosure_le_iff hqm).mpr ?_ hprev; rintro p (rfl | ⟨j, rfl⟩)
  · exact subset_quadraticModuleClosure _ (Or.inl rfl)
  · dsimp only; rw [show C (ε_prev j.1) - localSubsysPoly N i j.1 j.2 (V j.1) = (C (ε_cur j.1) -
        localSubsysPoly N i j.1 j.2 (V j.1)) + C (ε_prev j.1 - ε_cur j.1) by rw [map_sub]; ring]
    exact AddSubmonoid.add_mem _ (subset_quadraticModuleClosure _ (Or.inr ⟨j, rfl⟩))
      ((show (C (ε_prev j.1 - ε_cur j.1) : MvPolynomial (LocalVars n N i) ℝ) = C (Real.sqrt
        (ε_prev j.1 - ε_cur j.1)) ^ 2 by rw [← map_pow, Real.sq_sqrt (sub_nonneg.mpr
          (hmono j.1 j.2))]) ▸ hqm.sq_mem _)
/-- Iterative feasibility persistence of `condAsymptoticSOS` across stages. -/
theorem exists_condAsymptoticSOS_next_of_prev {i : Fin m} (hi : i ∈ N i) {ε : Fin m → ℕ → ℝ}
    {k : ℕ} (hprev : condAsymptoticSOS V f g N hi (ε i (k + 1)) (fun j ↦ ε j k))
    (hnonneg : 0 ≤ ε i (k + 1)) (hmono : ∀ j ∈ N i, ε j (k + 1) ≤ ε j k) :
    ∃ ε_next ∈ Icc 0 (ε i (k + 1)), condAsymptoticSOS V f g N hi ε_next (fun j ↦ ε j (k + 1)) :=
  ⟨ε i (k + 1), ⟨hnonneg, le_rfl⟩,
    condAsymptoticSOS_step_feasible (ε_cur := fun j ↦ ε j (k + 1)) hi hprev hmono⟩
/-- Global feasibility persistence of `condAsymptoticSOS` from initial bounds `ε₀, ε₁`. -/
theorem exists_forall_condAsymptoticSOS_of_zero (hi : ∀ i, i ∈ N i) {ε₀ ε₁ : Fin m → ℝ} (h01 : ∀ i,
    0 ≤ ε₁ i ∧ ε₁ i ≤ ε₀ i) (hinit : ∀ i, condAsymptoticSOS V f g N (hi i) (ε₁ i) ε₀) : ∃ ε : Fin m
    → ℕ → ℝ, (∀ i, ε i 0 = ε₀ i) ∧ (∀ i, ε i 1 = ε₁ i) ∧ (∀ i, Antitone (ε i)) ∧ (∀ i k, 0 ≤ ε i k)
    ∧ (∀ i k, condAsymptoticSOS V f g N (hi i) (ε i (k + 1)) (fun j ↦ ε j k)) :=
  ⟨fun i k ↦ if k = 0 then ε₀ i else ε₁ i, fun _ ↦ rfl, fun _ ↦ rfl, fun i a b hab ↦ by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ↓reduceIte] <;>
      first | exact le_rfl | exact (h01 i).2 | omega,
    fun i k ↦ by cases k with | zero => exact (h01 i).1.trans (h01 i).2 | succ _ => exact (h01 i).1,
    fun i k ↦ by cases k with | zero => simpa using hinit i | succ _ =>
      simpa using condAsymptoticSOS_step_feasible (ε_cur := ε₁) (hi i) (hinit i) fun j _ ↦
        (h01 j).2⟩
end
end
/-- Non-strict `condAsymptoticSOS` does not imply strict decrease `< 0` on `annularDomain`. -/
theorem not_strict_neg_of_condAsymptoticSOS_witness : let n : Fin 1 → ℕ := fun _ ↦ 1
    let V : ∀ i, MvPolynomial (Fin (n i)) ℝ := fun _ ↦ X 0 ^ 2
    let f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ := fun _ _ ↦ 0
    let g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ := fun _ _ ↦ 0
    let ε : Fin 1 → ℕ → ℝ := fun _ k ↦ 1 / (2 ^ k : ℝ)
    condAsymptoticSOS V f g (neighborSet g) ((hasNeighborScope_neighborSet g 0).1) (ε 0 1)
        (fun j ↦ ε j 0) ∧ ∃ x ∈ annularDomain (fun i y ↦ eval y (V i)) ε 0 0,
        ¬ eval x (subsysLieDeriv V f g 0) < 0 :=
  ⟨⟨0, fun _ ↦ 0, .zero, fun _ ↦ .zero, by
      rw [show localSubsysLieDeriv _ _ _ (neighborSet _) 0 = 0 by
        simp [localSubsysLieDeriv, restrictToLocal, subsysLieDeriv]]; simp⟩,
    ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ⟨by
        change (1 / (2 ^ 1 : ℝ) : ℝ) ≤ eval _ (X 0 ^ 2); simp; norm_num,
      (by change eval _ (X 0 ^ 2) ≤ (1 / (2 ^ 0 : ℝ) : ℝ); simp),
      fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩, by simp [subsysLieDeriv]⟩⟩
end SOSReduction
/-! ### 5. Sharpness Witnesses for Compact Sublevels and Zero Limits -/
section SharpnessWitnesses
private lemma hasDerivAt_fun_pi {ι : Type*} {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun τ ↦ f τ i) (f' i) t) : HasDerivAt f f' t :=
  hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt)
/-- Sharpness witness: `V(x, y) = x^2 + y^2 (1 - x y)^2` and `f(x, y) = (-x, y (1 + 2(1 - xy) -
4(1 - xy)^2))` satisfy local decrease and positive definiteness without compact sublevels, yet
`(1/4, 4)` escapes while `V → 0`. -/
theorem erratum1_noncompact_polynomial_counterexample : let n : Fin 1 → ℕ := fun _ ↦ 2
    let V : ∀ i, MvPolynomial (Fin (n i)) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 * (1 - X 0 * X 1) ^ 2
    let f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ := fun _ ↦
      ![-X 0, X 1 * (1 + 2 * (1 - X 0 * X 1) - 4 * (1 - X 0 * X 1) ^ 2)]
    let g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ := fun _ _ ↦ 0
    let ε : Fin 1 → ℕ → ℝ := fun _ k ↦ (1 / 16 : ℝ) / (2 ^ k : ℝ)
    eval (0 : Fin 2 → ℝ) (V 0) = 0 ∧ (∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → 0 < eval z (V 0)) ∧
      (∀ r : Fin 2, eval (0 : Fin 2 → ℝ) (f 0 r) = 0) ∧ StrictAnti (ε 0) ∧
      Tendsto (ε 0) atTop (𝓝 0) ∧ (∀ k : ℕ, ∀ x ∈ annularDomain (fun i y ↦ eval y (V i)) ε 0 k,
        eval x (subsysLieDeriv V f g 0) < 0) ∧
      ¬ IsCompact {z : EuclideanSpace ℝ (Fin 2) | eval z (V 0) ≤ ε 0 0} ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j)),
        x 0 ∈ sublevelDomain (fun i y ↦ eval y (V i)) (fun i ↦ ε i 0) ∧
        IsInterconnectedForwardSol (fullInterconnectedEval f g) x ∧
        Tendsto (fun t ↦ eval (subsysProj n 0 (x t)) (V 0)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ ‖x t‖) atTop atTop ∧ ¬ Tendsto x atTop (𝓝 0) := by
  dsimp only; let n : Fin 1 → ℕ := fun _ ↦ 2
  let V : ∀ i, MvPolynomial (Fin (n i)) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 * (1 - X 0 * X 1) ^ 2
  let f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ :=
    fun _ ↦ ![-X 0, X 1 * (1 + 2 * (1 - X 0 * X 1) - 4 * (1 - X 0 * X 1) ^ 2)]
  let g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ := fun _ _ ↦ 0
  let ε : Fin 1 → ℕ → ℝ := fun _ k ↦ (1 / 16 : ℝ) / (2 ^ k : ℝ)
  have hV_pos (z : EuclideanSpace ℝ (Fin 2)) (hne : z ≠ 0) : 0 < eval z (V 0) := by
    let w := z 1 * (1 - z 0 * z 1)
    rw [show eval (z : Fin 2 → ℝ) (V 0) = z 0 ^ 2 + w ^ 2 by simp [V, w]; ring]; by_contra! hle
    have hz0 : z 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (z 0), sq_nonneg w])
    have hz1 : z 1 = 0 := by
      simpa [hz0, w] using sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w] : w ^ 2 = 0)
    exact hne (by ext r; fin_cases r <;> [exact hz0; exact hz1])
  have hdec k p (hp : p ∈ annularDomain (fun i y ↦ eval y (V i)) ε 0 k) :
      eval p (subsysLieDeriv V f g 0) < 0 := by
    let x := subsysProj n 0 p 0; let y := subsysProj n 0 p 1; let u := 1 - x * y
    have hV_eq : eval (subsysProj n 0 p) (V 0) = x ^ 2 + (y * u) ^ 2 := by simp [V, x, y, u]; ring
    have hV_le : x ^ 2 + (y * u) ^ 2 ≤ 1 / 16 :=
      hV_eq ▸ hp.2.1.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    have hu_prod : u * (1 - u) ≤ 1 / 32 := by
      rw [show u * (1 - u) = x * (y * u) by dsimp [u]; ring]; nlinarith [sq_nonneg (x - y * u)]
    rw [show eval p (subsysLieDeriv V f g 0) = -2 * x ^ 2 + 2 * (y * u) ^ 2 * (-1 + 8 * (u * (1 -
        u))) by rw [eval_subsysLieDeriv, Fin.sum_univ_two, show pderiv (0 : Fin 2) (V 0) = 2 * X 0
      - 2 * X 1 ^ 3 * (1 - X 0 * X 1) by simp [V]; ring, show pderiv (1 : Fin 2) (V 0) = 2 * X 1 *
      (1 - X 0 * X 1) * (1 - 2 * X 0 * X 1) by simp [V]; ring]; simp [f, g, x, y, u]; ring]
    nlinarith [sq_nonneg x, sq_nonneg (y * u),
      (by rw [← hV_eq]; exact (by dsimp [ε]; positivity : 0 < ε 0 (k + 1)).trans_le hp.1 :
        0 < x ^ 2 + (y * u) ^ 2)]
  have hnot_comp : ¬ IsCompact {z : EuclideanSpace ℝ (Fin 2) | eval z (V 0) ≤ ε 0 0} := by
    intro hcomp; obtain ⟨B, hB⟩ := hcomp.isBounded.exists_norm_le; let N : ℕ := ⌈max B 0⌉₊ + 4
    let zN : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((N : ℝ)⁻¹), (N : ℝ)]
    have hN_ge : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have hzN : zN ∈ {z : EuclideanSpace ℝ (Fin 2) | eval z (V 0) ≤ ε 0 0} := by
      change eval zN (V 0) ≤ 1 / 16 / 2 ^ 0
      rw [show eval zN (V 0) = (N : ℝ)⁻¹ ^ 2 by simp [V, zN], pow_zero, div_one]
      simpa [one_div, inv_pow] using one_div_le_one_div_of_le (by norm_num)
        (by nlinarith : (16 : ℝ) ≤ (N : ℝ) ^ 2)
    have := Nat.le_ceil (max B 0); have := le_max_left B 0
    linarith [hB zN hzN, show (N : ℝ) ≤ ‖zN‖ by simpa [zN] using PiLp.norm_apply_le zN 1,
      show B < (N : ℝ) by dsimp [N]; push_cast; linarith]
  have hexp (t : ℝ) : (4⁻¹ : ℝ) * Real.exp (-t) * (4 * Real.exp t) = 1 := by rw [mul_mul_mul_comm,
    show (4⁻¹ : ℝ) * 4 = 1 by norm_num, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let x_sol t := assembleState n fun _ ↦ WithLp.toLp 2 ![(4⁻¹ : ℝ) * Real.exp (-t), 4 * Real.exp t]
  have hx_sol_ode : IsInterconnectedForwardSol (fullInterconnectedEval f g) x_sol :=
    ⟨((EuclideanSpace.equiv _ ℝ).symm.continuous.comp (continuous_pi fun ⟨i, r⟩ ↦ by
      fin_cases i; fin_cases r <;> [exact continuous_const.mul (Real.continuous_exp.comp
        continuous_neg); exact continuous_const.mul Real.continuous_exp])).continuousOn, fun t _ ↦
      (((EuclideanSpace.equiv (Σ j, Fin (n j)) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_fun_pi (ι := Σ j, Fin (n j)) fun ⟨i, r⟩ ↦ by
          fin_cases i; fin_cases r
          · exact ((hasDerivAt_id t).neg.exp.const_mul 4⁻¹).congr_deriv (by simp [x_sol, f, g])
          · refine ((Real.hasDerivAt_exp t).const_mul 4).congr_deriv ?_
            change 4 * Real.exp t = (fullInterconnectedEval f g (x_sol t)) ⟨0, 1⟩
            rw [show (fullInterconnectedEval f g (x_sol t)) ⟨0, 1⟩ = 4 * Real.exp t * (1 + 2 *
              (1 - 4⁻¹ * Real.exp (-t) * (4 * Real.exp t)) - 4 * (1 - 4⁻¹ * Real.exp (-t) *
              (4 * Real.exp t)) ^ 2) by simp [x_sol, f, g], hexp t]; ring))).hasDerivWithinAt⟩
  have hV_tend : Tendsto (fun t ↦ eval (subsysProj n 0 (x_sol t)) (V 0)) atTop (𝓝 0) := by
    simp_rw [show ∀ t, eval (subsysProj n 0 (x_sol t)) (V 0) = (1 / 16 : ℝ) * Real.exp (-2 * t)
      from fun t ↦ by rw [show eval (subsysProj n 0 (x_sol t)) (V 0) = (4⁻¹ * Real.exp (-t)) ^ 2
        + (4 * Real.exp t) ^ 2 * (1 - 4⁻¹ * Real.exp (-t) * (4 * Real.exp t)) ^ 2 by
        simp [x_sol, V], hexp t, mul_pow, show Real.exp (-t) ^ 2 = Real.exp (-2 * t) by
        rw [← Real.exp_nat_mul]; congr 1; ring]; ring_nf]
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : (-2 : ℝ) < 0))).const_mul (1 / 16 : ℝ)
  have hnorm_top : Tendsto (fun t ↦ ‖x_sol t‖) atTop atTop := tendsto_atTop_mono (fun t ↦ by
    have : ‖subsysProj n 0 (x_sol t) 1‖ = 4 * Real.exp t := by
      simp [x_sol, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    linarith [PiLp.norm_apply_le (subsysProj n 0 (x_sol t)) 1, norm_subsysProj_le n 0 (x_sol t)])
    (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  exact ⟨by simp, hV_pos, fun r ↦ by fin_cases r <;> simp, fun _ _ hab ↦ div_lt_div_of_pos_left
    (by norm_num) (by positivity) (pow_lt_pow_right₀ (by norm_num) hab), by
      simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).const_mul (1 / 16 : ℝ),
    hdec, hnot_comp, x_sol, fun i ↦ by fin_cases i; simp [x_sol]; norm_num, hx_sol_ode,
    hV_tend, hnorm_top, fun h0 ↦ by
      obtain ⟨t, h1, h2⟩ := ((by simpa using h0.norm : Tendsto (fun t ↦ ‖x_sol t‖) atTop
        (𝓝 0)).eventually (Iio_mem_nhds one_pos) |>.and (hnorm_top.eventually
        (Ici_mem_atTop 1))).exists; linarith⟩
/-- Sharpness witness: two stable isolated subsystems `f_i(x_i) = -x_i` with initial SOS Lyapunov
certification, compact `{z | V_i(z) ≤ ε_i^0}`, `g_i(0) = 0`, vanishing neighbor-zero interaction,
`ε_i^k ↓ 1 > 0`, and strict decrease on `annularDomain`, yet `0` is not Lyapunov stable. -/
theorem erratum3_pos_limit_not_lyapunov_stable_witness : let n : Fin 2 → ℕ := fun _ ↦ 1
    let V : ∀ i, MvPolynomial (Fin (n i)) ℝ := fun _ ↦ X 0 ^ 2
    let f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ := fun _ ↦ ![-X 0]
    let g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ := fun i ↦ match i with
      | 0 => ![2 * X ⟨1, 0⟩ * (1 - X ⟨0, 0⟩ ^ 2)] | 1 => ![2 * X ⟨0, 0⟩ * (1 - X ⟨1, 0⟩ ^ 2)]
    let ε : Fin 2 → ℕ → ℝ := fun _ k ↦ 1 + 1 / (10 * (2 ^ k : ℝ))
    (∀ i, IsSubsysInitLyapunovSOS (V i) (f i) (X 0 ^ 2) (2 * X 0 ^ 2) (X 0 ^ 2) 1) ∧
      (∀ i, IsCompact {z : EuclideanSpace ℝ (Fin 1) | eval z (V i) ≤ ε i 0}) ∧
      (∀ i k, eval (0 : (Σ j, Fin (n j)) → ℝ) (g i k) = 0) ∧ (∀ i k (x : (Σ j, Fin (n j)) → ℝ),
        x ⟨1 - i, 0⟩ = 0 → eval x (g i k) = 0) ∧ (∀ i, StrictAnti (ε i)) ∧
      (∀ i, Tendsto (ε i) atTop (𝓝 1)) ∧ (∀ i k, ∀ x ∈ annularDomain (fun j y ↦ eval y (V j))
        ε i k, eval x (subsysLieDeriv V f g i) < 0) ∧ ¬ IsInterconnectedLyapunovStableIn
        (fullInterconnectedEval f g) (sublevelDomain (fun i y ↦ eval y (V i)) (fun i ↦ ε i 0)) :=
  by
  dsimp only; let n : Fin 2 → ℕ := fun _ ↦ 1; let V : ∀ i, MvPolynomial (Fin (n i)) ℝ :=
    fun _ ↦ X 0 ^ 2; let f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ := fun _ ↦ ![-X 0]
  let g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ := fun i ↦ match i with
    | 0 => ![2 * X ⟨1, 0⟩ * (1 - X ⟨0, 0⟩ ^ 2)] | 1 => ![2 * X ⟨0, 0⟩ * (1 - X ⟨1, 0⟩ ^ 2)]
  let ε : Fin 2 → ℕ → ℝ := fun _ k ↦ 1 + 1 / (10 * (2 ^ k : ℝ))
  have hpos_sq : IsSubsysPosDefOn univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ eval z (X 0 ^ 2)) :=
    ⟨mem_univ _, by simp, fun z _ hz ↦ by
      simpa using sq_pos_of_ne_zero (fun h0 ↦ hz (by ext r; fin_cases r; exact h0))⟩
  have hinit i : IsSubsysInitLyapunovSOS (V i) (f i) (X 0 ^ 2) (2 * X 0 ^ 2) (X 0 ^ 2) 1 :=
    ⟨one_pos, by simp [V], fun j ↦ by fin_cases j; simp [f], hpos_sq,
      ⟨mem_univ _, by simp, fun z _ hz ↦ by
        simpa using mul_pos two_pos (hpos_sq.2.2 z (mem_univ _) hz)⟩, hpos_sq,
      by rw [show V i - X 0 ^ 2 = 0 by simp [V]]; exact zero_mem _,
      by rw [show (-∑ j : Fin 1, pderiv j (V i) * f i j) - 2 * X 0 ^ 2 = 0 by
          rw [Fin.sum_univ_one, show pderiv (0 : Fin 1) (V i) = 2 * X 0 by simp [V]]; simp [f]
          ring]; exact zero_mem _⟩
  have hcomp i : IsCompact {z : EuclideanSpace ℝ (Fin 1) | eval z (V i) ≤ ε i 0} :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).of_isClosed_subset (isClosed_le
      ((MvPolynomial.continuous_eval (V i)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous)
      continuous_const) fun z hz ↦ by
        rw [mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (by norm_num)
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, mem_ofPred_eq] at *
        simp only [V, ε, map_pow, MvPolynomial.eval_X] at hz; norm_num at hz ⊢; linarith
  have hg_nb i k (x : (Σ j, Fin (n j)) → ℝ) (hx : x ⟨1 - i, 0⟩ = 0) : eval x (g i k) = 0 := by
    fin_cases i <;> fin_cases k <;> simp_all [g]
  have hdec i k p (hp : p ∈ annularDomain (fun j y ↦ eval y (V j)) ε i k) :
      eval p (subsysLieDeriv V f g i) < 0 := by
    let u := subsysProj n i p 0; let v := subsysProj n (1 - i) p 0
    have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    have hu_gt : 1 < u ^ 2 := by
      have : (0 : ℝ) < 1 / (10 * (2 ^ (k + 1) : ℝ)) := by positivity
      have hlo := hp.1; simp only [V, ε, map_pow, MvPolynomial.eval_X] at hlo; linarith
    have hε_le m' : ε m' k ≤ 11 / 10 := by
      dsimp [ε]; rw [show (11 / 10 : ℝ) = 1 + 1 / (10 * 1) by norm_num]
      gcongr; exact one_le_pow₀ (by norm_num)
    have hu_le : u ^ 2 ≤ 11 / 10 := (by simpa [V, u] using hp.2.1 : u ^ 2 ≤ ε i k).trans (hε_le i)
    have hv_le : v ^ 2 ≤ 11 / 10 :=
      (by simpa [V, v] using hp.2.2 (1 - i) hne : v ^ 2 ≤ ε (1 - i) k).trans (hε_le (1 - i))
    rw [show eval p (subsysLieDeriv V f g i) = -2 * u ^ 2 + 4 * u * v * (1 - u ^ 2) by
      rw [eval_subsysLieDeriv, Fin.sum_univ_one, show pderiv (0 : Fin 1) (V i) = 2 * X 0 by
        simp [V]]; fin_cases i <;> · simp [f, g, u, v, subsysProj_apply]; ring]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (u + v))) (by linarith
      : 0 ≤ u ^ 2 - 1), mul_le_mul (by linarith : u ^ 2 + v ^ 2 ≤ 11 / 5) (by linarith : u ^ 2 - 1
      ≤ 1 / 10) (by linarith) (by norm_num), show 2 * (u ^ 2 + v ^ 2) * (u ^ 2 - 1) - 4 * u * v *
      (1 - u ^ 2) = 2 * (u + v) ^ 2 * (u ^ 2 - 1) by ring]
  have hnot_stable : ¬ IsInterconnectedLyapunovStableIn (fullInterconnectedEval f g)
      (sublevelDomain (fun i y ↦ eval y (V i)) (fun i ↦ ε i 0)) := by
    intro hstab; obtain ⟨δ, hδ_pos, hδ⟩ := hstab (1 / 2) (by norm_num)
    let c := min (δ / 4) (1 / 2); have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
    have hc_le : c ≤ 1 / 2 := min_le_right _ _; let A := 1 / c ^ 2 - 2
    have hA_ge : 2 ≤ A := by
      have : 4 ≤ 1 / c ^ 2 := (le_div_iff₀ (sq_pos_of_pos hc_pos)).mpr (by nlinarith); linarith
    let D (t : ℝ) := 2 + A * Real.exp (-2 * t); have hD_pos t : 0 < D t := by
      dsimp [D]; linarith [mul_pos (by linarith : 0 < A) (Real.exp_pos (-2 * t))]
    have hnorm2 (s : ℝ) : ‖assembleState n fun _ ↦ WithLp.toLp 2 ![s]‖ ^ 2 = 2 * s ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, Fin.sum_univ_two]; simp [sq_abs]; ring
    let x_sol t := assembleState n fun _ ↦ WithLp.toLp 2 ![(Real.sqrt (D t))⁻¹]
    have hx_ode : IsInterconnectedForwardSol (fullInterconnectedEval f g) x_sol :=
      ⟨((EuclideanSpace.equiv _ ℝ).symm.continuous.comp (continuous_pi fun ⟨i, r⟩ ↦ by
        fin_cases i <;> fin_cases r <;> exact ((continuous_const.add (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sqrt).inv₀
            fun t ↦ (Real.sqrt_pos.mpr (hD_pos t)).ne')).continuousOn, fun t _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        have hDd : HasDerivAt D (-2 * A * Real.exp (-2 * t)) t := (((Real.hasDerivAt_exp
          (-2 * t)).comp t hlin).const_mul A).const_add 2 |>.congr_deriv (by ring)
        refine ((EuclideanSpace.equiv (Σ j, Fin (n j)) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_fun_pi (ι := Σ j, Fin (n j)) fun ⟨i, r⟩ ↦ by
            have hDt := hD_pos t; have hsn := (Real.sqrt_pos.mpr hDt).ne'
            have hrhs : eval (x_sol t) (fullInterconnectedField f g ⟨i, r⟩) = (Real.sqrt (D t))⁻¹ *
                (1 - 2 * (D t)⁻¹) := by
              change (fullInterconnectedEval f g (x_sol t)) ⟨i, r⟩ = _
              fin_cases i <;> fin_cases r <;>
                (simp [fullInterconnectedEval_apply, f, g, x_sol, Real.sq_sqrt hDt.le]; ring)
            fin_cases i <;> fin_cases r <;> refine ((hDd.sqrt hDt.ne').inv hsn).congr_deriv (by
              rw [hrhs, show 1 - 2 * (D t)⁻¹ = A * Real.exp (-2 * t) / D t by
                dsimp [D]; field_simp [hDt.ne']; ring, Real.sq_sqrt hDt.le]
              field_simp [hsn, hDt.ne']))).hasDerivWithinAt⟩
    have hx_0_val : (Real.sqrt (D 0))⁻¹ = c := by
      rw [show D 0 = 1 / c ^ 2 by dsimp [D, A]; simp,
        one_div, Real.sqrt_inv, Real.sqrt_sq hc_pos.le, inv_inv]
    have hbound := hδ x_sol hx_ode (fun i ↦ by simp [V, ε, x_sol, hx_0_val]; nlinarith)
      (lt_of_pow_lt_pow_left₀ 2 hδ_pos.le (by
        rw [hnorm2, hx_0_val]; have := min_le_left (δ / 4) (1 / 2); nlinarith))
      (Real.log A) (Real.log_nonneg (by linarith))
    have hD_hit : D (Real.log A) < 4 := by
      have hAp : 0 < A := by linarith
      dsimp [D]; rw [show -2 * Real.log A = -(2 : ℕ) * Real.log A by norm_num, neg_mul,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hAp, show A * (A ^ 2)⁻¹ = 1 / A by
        field_simp [hAp.ne']]; linarith [one_div_le_one_div_of_le (by norm_num) hA_ge]
    nlinarith [norm_nonneg (x_sol (Real.log A)), show 1 / 4 < ‖x_sol (Real.log A)‖ ^ 2 by
      rw [hnorm2, inv_pow, Real.sq_sqrt (hD_pos _).le]
      linarith [(inv_lt_inv₀ (by norm_num) (hD_pos (Real.log A))).mpr hD_hit]]
  exact ⟨hinit, hcomp, fun i k ↦ hg_nb i k 0 rfl, hg_nb,
    fun i _ _ hab ↦ (by dsimp [ε]; gcongr; norm_num), fun i ↦ by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const (1 / 10 : ℝ))
      simpa [ε, div_eq_mul_inv] using h, hdec, hnot_stable⟩
end SharpnessWitnesses
end Papers.arxiv_1501_05266
