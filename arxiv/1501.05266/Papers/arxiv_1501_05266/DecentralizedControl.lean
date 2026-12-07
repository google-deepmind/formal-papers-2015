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
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.MvPolynomial.Jacobian

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Decentralized Sum-of-Squares Control for Interconnected Polynomial Systems

Formalizes decentralized control design and closed-loop stabilization from Section V of Kundu and
Anghel ("A Sum-of-Squares approach to the Stability and Control of Interconnected Systems using
Vector Lyapunov Functions", `arXiv:1501.05266v2`) under standard Lean axioms.

## Main declarations

* **Subsystems & Lie derivatives**: `ctrlSubsys`, `ctrlEmbedSubsys`, `CtrlNeighborVar`,
  `neighborEmbed`, `ctrlProjNeighbor`, `ctrlLieDeriv`, `uncontrolledLieDeriv`.
* **Active set & SOS control**: `controlActivationSet`, `notMem_controlActivationSet_iff`,
  `mem_controlActivationSet_iff_neighbor`, `IsControlStrictFeasible`, `IsControlSOSFeasible`,
  `mem_quadraticModuleClosure_controlQuadModGen_iff`, `IsUncontrolledStepSOSFeasible`,
  `isControlSOSFeasible_of_strictInequality_of_compact_certificate`,
  `isControlSOSFeasible_of_strictInequality_of_sublevel_compact`.
* **Closed-loop stability & witness**: `ctrlAnnularDomain`, `ctrlSublevelDomain`,
  `effectiveFeedback`, `controlledSubsystemDyn`, `closedLoopControlledField`,
  `IsControlledStepSOSFeasible`, `stagewise_strict_descent`,
  `closedLoop_asymptotic_stability_of_annular_descent`,
  `existsUnique_globalODESol_closedLoopControlledField_tendsto_zero`, witness `witnessCtrl`.

## Source correspondence & Formalization Notes

Corresponds to Section V ("Decentralized Control", Eqs. (18)–(21), lines 370–408) of
`arXiv:1501.05266v2`: active set $\mathcal{U}^k$ (Eq. (18)), neighborhood reduction, strict
control inequality (Eq. (19), `IsControlStrictFeasible`), Putinar SOS certificate (Eq. (20),
`IsControlSOSFeasible`), Step-3 iteration, and closed-loop asymptotic stability (Eq. (21)).
Non-strict SOS (Eq. (20)) certifies non-positivity rather than strict decrease; see
`Papers/arxiv_1501_05266/README.md` (`## Formalization Notes`, Item 2).
-/

@[expose] public section

open Filter MvPolynomial Set Topology
open scoped BigOperators

namespace Papers.arxiv_1501_05266

/-! ### 1. Subsystem Projections, Neighborhood Space, and Lie Derivatives -/

section Subsystems
variable {m : ℕ} {n : Fin m → ℕ}
/-- Projection of the full state onto the `i`-th subsystem Euclidean state space. -/
def ctrlSubsys (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    EuclideanSpace ℝ (Fin (n i)) := WithLp.toLp 2 (fun r ↦ x ⟨i, r⟩)
theorem ctrlSubsys_def (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    ctrlSubsys i x = WithLp.toLp 2 (fun r ↦ x ⟨i, r⟩) := rfl
@[simp, grind =]
theorem ctrlSubsys_apply (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) (r : Fin (n i)) :
    ctrlSubsys i x r = x ⟨i, r⟩ := rfl
/-- `ctrlSubsys i` as a continuous linear map. -/
noncomputable def ctrlSubsysCLM (i : Fin m) :
    EuclideanSpace ℝ (Σ j, Fin (n j)) →L[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := ctrlSubsys i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =]
theorem ctrlSubsysCLM_apply (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    ctrlSubsysCLM i x = ctrlSubsys i x := rfl
/-- Fréchet differentiability of `ctrlSubsys i`. -/
theorem hasFDerivAt_ctrlSubsys (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    HasFDerivAt (ctrlSubsys i) (ctrlSubsysCLM i) x := (ctrlSubsysCLM i).hasFDerivAt
/-- Lift a subsystem polynomial in `Fin (n i)` to `MvPolynomial (Σ j, Fin (n j)) ℝ`. -/
noncomputable def ctrlEmbedSubsys (i : Fin m) :
    MvPolynomial (Fin (n i)) ℝ →+* MvPolynomial (Σ j, Fin (n j)) ℝ :=
  (MvPolynomial.rename (fun r : Fin (n i) ↦ (⟨i, r⟩ : Σ j, Fin (n j)))).toRingHom
theorem ctrlEmbedSubsys_def (i : Fin m) : ctrlEmbedSubsys (n := n) i =
    (MvPolynomial.rename (fun r : Fin (n i) ↦ (⟨i, r⟩ : Σ j, Fin (n j)))).toRingHom := rfl
@[simp, grind =]
theorem eval_ctrlEmbedSubsys (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j)))
    (p : MvPolynomial (Fin (n i)) ℝ) : eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlEmbedSubsys i p) =
      eval (ctrlSubsys i x : Fin (n i) → ℝ) p := by
  rw [ctrlEmbedSubsys_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename]; rfl
/-- Variable index type for the neighborhood subsystem `N i` of cardinality `∑ j ∈ N i, n j`. -/
abbrev CtrlNeighborVar (n : Fin m → ℕ) (N : Fin m → Finset (Fin m)) (i : Fin m) : Type :=
  Σ j : {j : Fin m // j ∈ N i}, Fin (n j.1)
/-- Cardinality of `CtrlNeighborVar n N i` equals `∑ j ∈ N i, n j`. -/
theorem card_ctrlNeighborVar (N : Fin m → Finset (Fin m)) (i : Fin m) :
    Fintype.card (CtrlNeighborVar n N i) = ∑ j ∈ N i, n j := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact Finset.sum_coe_sort (N i) (fun j ↦ n j)
/-- Ring embedding of neighborhood polynomials into full-state polynomials. -/
noncomputable def neighborEmbed (N : Fin m → Finset (Fin m)) (i : Fin m) :
    MvPolynomial (CtrlNeighborVar n N i) ℝ →+* MvPolynomial (Σ j, Fin (n j)) ℝ :=
  (MvPolynomial.rename (fun v : CtrlNeighborVar n N i ↦ (⟨v.1.1, v.2⟩ : Σ j, Fin (n j)))).toRingHom
theorem neighborEmbed_def (N : Fin m → Finset (Fin m)) (i : Fin m) :
    neighborEmbed (n := n) N i = (MvPolynomial.rename
      (fun v : CtrlNeighborVar n N i ↦ (⟨v.1.1, v.2⟩ : Σ j, Fin (n j)))).toRingHom := rfl
/-- Ring projection from full-state polynomials to neighborhood polynomials (zero outside `N i`). -/
noncomputable def ctrlProjNeighbor (N : Fin m → Finset (Fin m)) (i : Fin m) :
    MvPolynomial (Σ j, Fin (n j)) ℝ →+* MvPolynomial (CtrlNeighborVar n N i) ℝ :=
  let _ := Classical.propDecidable
  eval₂Hom C (fun v ↦ if h : v.1 ∈ N i then X ⟨⟨v.1, h⟩, v.2⟩ else 0)
@[simp]
private theorem ctrlProjNeighbor_neighborEmbed (N : Fin m → Finset (Fin m)) (i : Fin m)
    (q : MvPolynomial (CtrlNeighborVar n N i) ℝ) :
    ctrlProjNeighbor N i (neighborEmbed N i q) = q := by classical
  have hcomp : (ctrlProjNeighbor (n := n) N i).comp (neighborEmbed (n := n) N i) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext (fun r ↦ by simp [ctrlProjNeighbor, neighborEmbed_def])
      fun v ↦ by
        simp only [RingHom.comp_apply, neighborEmbed_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          rename_X, ctrlProjNeighbor, coe_eval₂Hom, eval₂_X, RingHom.id_apply]
        exact dite_eq_left v.1.2
  exact RingHom.congr_fun hcomp q
/-- Any polynomial with variables in `N i` is recovered from its neighborhood projection. -/
theorem neighborEmbed_ctrlProjNeighbor_of_vars {N : Fin m → Finset (Fin m)} {i : Fin m}
    {p : MvPolynomial (Σ j, Fin (n j)) ℝ} (hp : ∀ v ∈ p.vars, v.1 ∈ N i) :
    neighborEmbed N i (ctrlProjNeighbor N i p) = p := by classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd]; congr 1
  · simp [ctrlProjNeighbor, neighborEmbed_def]
  · refine Finsupp.prod_congr fun v hv ↦ ?_
    have hv_mem : v.1 ∈ N i := hp v (by rw [mem_vars_iff_mem_support]; exact ⟨d, hd, hv⟩)
    simp only [map_pow, ctrlProjNeighbor, coe_eval₂Hom, eval₂_X, dite_eq_left hv_mem,
      neighborEmbed_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
private theorem vars_ctrlEmbedSubsys_subset {j : Fin m} {p : MvPolynomial (Fin (n j)) ℝ}
    {v : Σ l, Fin (n l)} (hv : v ∈ (ctrlEmbedSubsys j p).vars) : v.1 = j := by
  rw [ctrlEmbedSubsys_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hv
  exact congrArg Sigma.fst (Finset.mem_image.mp (vars_rename
    (fun r ↦ (⟨j, r⟩ : Σ l, Fin (n l))) p hv)).choose_spec.2.symm
private theorem neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys {N : Fin m → Finset (Fin m)}
    {i j : Fin m} (hj : j ∈ N i) (p : MvPolynomial (Fin (n j)) ℝ) :
    neighborEmbed N i (ctrlProjNeighbor N i (ctrlEmbedSubsys j p)) = ctrlEmbedSubsys j p :=
  neighborEmbed_ctrlProjNeighbor_of_vars fun _ hv ↦ (vars_ctrlEmbedSubsys_subset hv) ▸ hj
private lemma isSumSq_map_ringHom {α β : Type*} (φ : MvPolynomial α ℝ →+* MvPolynomial β ℝ)
    {s : MvPolynomial α ℝ} (hs : IsSumSq s) : IsSumSq (φ s) := by
  induction hs with
  | zero => simp [IsSumSq.zero]
  | sq_add a b ih => rw [map_add, map_mul]; exact (IsSumSq.mul_self _).add ih
private theorem isSumSq_neighborEmbed (N : Fin m → Finset (Fin m)) (i : Fin m)
    {s : MvPolynomial (CtrlNeighborVar n N i) ℝ} (hs : IsSumSq s) :
    IsSumSq (neighborEmbed N i s) := isSumSq_map_ringHom (neighborEmbed N i) hs
theorem isSumSq_iff_isSumSq_neighborEmbed (N : Fin m → Finset (Fin m)) (i : Fin m)
    (s : MvPolynomial (CtrlNeighborVar n N i) ℝ) : IsSumSq s ↔ IsSumSq (neighborEmbed N i s) :=
  ⟨isSumSq_neighborEmbed N i, fun hs ↦ by
    simpa only [ctrlProjNeighbor_neighborEmbed] using
      isSumSq_map_ringHom (ctrlProjNeighbor N i) hs⟩
/-- Restrict a full-system state `x` to the neighborhood state space of subsystem `i`. -/
def ctrlSubsysNeighbor (N : Fin m → Finset (Fin m)) (i : Fin m)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) : EuclideanSpace ℝ (CtrlNeighborVar n N i) :=
  WithLp.toLp 2 (fun v ↦ x ⟨v.1.1, v.2⟩)
@[simp, grind =]
theorem ctrlSubsysNeighbor_apply (N : Fin m → Finset (Fin m)) (i : Fin m)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) (v : CtrlNeighborVar n N i) :
    ctrlSubsysNeighbor N i x v = x ⟨v.1.1, v.2⟩ := rfl
@[simp, grind =]
theorem eval_neighborEmbed (N : Fin m → Finset (Fin m)) (i : Fin m)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) (q : MvPolynomial (CtrlNeighborVar n N i) ℝ) :
    eval (x : (Σ j, Fin (n j)) → ℝ) (neighborEmbed N i q) = eval (ctrlSubsysNeighbor N i x :
      CtrlNeighborVar n N i → ℝ) q := by
  rw [neighborEmbed_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename]; rfl
/-- Extend a neighborhood state by zero outside `N i` to the full state space. -/
noncomputable def ctrlExtendNeighbor (N : Fin m → Finset (Fin m)) (i : Fin m)
    (y : EuclideanSpace ℝ (CtrlNeighborVar n N i)) : EuclideanSpace ℝ (Σ j, Fin (n j)) :=
  let _ := Classical.propDecidable
  WithLp.toLp 2 (fun v ↦ if h : v.1 ∈ N i then y ⟨⟨v.1, h⟩, v.2⟩ else 0)
@[simp]
private theorem ctrlSubsysNeighbor_ctrlExtendNeighbor (N : Fin m → Finset (Fin m)) (i : Fin m)
    (y : EuclideanSpace ℝ (CtrlNeighborVar n N i)) :
    ctrlSubsysNeighbor N i (ctrlExtendNeighbor N i y) = y := by classical
  ext v; simp only [ctrlSubsysNeighbor_apply, ctrlExtendNeighbor]; exact dite_eq_left v.1.2
private theorem ctrlSubsys_ctrlExtendNeighbor_of_mem {N : Fin m → Finset (Fin m)} {i j : Fin m}
    (hj : j ∈ N i) (y : EuclideanSpace ℝ (CtrlNeighborVar n N i)) (r : Fin (n j)) :
    ctrlSubsys j (ctrlExtendNeighbor N i y) r = y ⟨⟨j, hj⟩, r⟩ := by classical
  simp only [ctrlSubsys_apply, ctrlExtendNeighbor]; exact dite_eq_left hj
private theorem eval_ctrlExtendNeighbor_neighborEmbed (N : Fin m → Finset (Fin m)) (i : Fin m)
    (y : CtrlNeighborVar n N i → ℝ) (q : MvPolynomial (CtrlNeighborVar n N i) ℝ) :
    eval (ctrlExtendNeighbor N i (WithLp.toLp 2 y) : (Σ j, Fin (n j)) → ℝ)
      (neighborEmbed N i q) = eval y q := by
  rw [eval_neighborEmbed, ctrlSubsysNeighbor_ctrlExtendNeighbor]
private theorem eval_ctrlExtendNeighbor_ctrlEmbedSubsys {N : Fin m → Finset (Fin m)} {i j : Fin m}
    (hj : j ∈ N i) (y : CtrlNeighborVar n N i → ℝ) (p : MvPolynomial (Fin (n j)) ℝ) :
    eval (ctrlSubsys j (ctrlExtendNeighbor N i (WithLp.toLp 2 y)) : Fin (n j) → ℝ) p =
      eval y (ctrlProjNeighbor N i (ctrlEmbedSubsys j p)) := by
  conv_lhs => rw [← eval_ctrlEmbedSubsys, ← neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hj,
    eval_ctrlExtendNeighbor_neighborEmbed]
/-- Polynomial Lie derivative of `V i` along the controlled subsystem dynamics `f i + g i + F i`. -/
noncomputable def ctrlLieDeriv (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (F : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ) (i : Fin m) :
    MvPolynomial (Σ j, Fin (n j)) ℝ := ∑ r : Fin (n i), ctrlEmbedSubsys i (pderiv r (V i)) *
    (ctrlEmbedSubsys i (f i r) + g i r + ctrlEmbedSubsys i (F i r))
theorem ctrlLieDeriv_def (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (F : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ) (i : Fin m) :
    ctrlLieDeriv V f g F i = ∑ r : Fin (n i), ctrlEmbedSubsys i (pderiv r (V i)) *
      (ctrlEmbedSubsys i (f i r) + g i r + ctrlEmbedSubsys i (F i r)) := rfl
@[simp, grind =]
theorem eval_ctrlLieDeriv (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (F : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g F i) =
      ∑ r : Fin (n i), eval (ctrlSubsys i x : Fin (n i) → ℝ) (pderiv r (V i)) *
        (eval (ctrlSubsys i x : Fin (n i) → ℝ) (f i r) + eval (x : (Σ j, Fin (n j)) → ℝ) (g i r) +
          eval (ctrlSubsys i x : Fin (n i) → ℝ) (F i r)) := by simp [ctrlLieDeriv_def]
/-- Polynomial Lie derivative of `V i` along the uncontrolled subsystem dynamics `f i + g i`. -/
noncomputable def uncontrolledLieDeriv (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (i : Fin m) :
    MvPolynomial (Σ j, Fin (n j)) ℝ :=
  ∑ r : Fin (n i), ctrlEmbedSubsys i (pderiv r (V i)) * (ctrlEmbedSubsys i (f i r) + g i r)
theorem uncontrolledLieDeriv_def (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (i : Fin m) :
    uncontrolledLieDeriv V f g i = ∑ r : Fin (n i),
      ctrlEmbedSubsys i (pderiv r (V i)) * (ctrlEmbedSubsys i (f i r) + g i r) := rfl
/-- With zero feedback, `ctrlLieDeriv` coincides with `uncontrolledLieDeriv`. -/
@[simp, grind =]
theorem ctrlLieDeriv_zero_eq_uncontrolledLieDeriv (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (i : Fin m) :
    ctrlLieDeriv V f g (fun _ _ ↦ 0) i = uncontrolledLieDeriv V f g i := by
  simp [ctrlLieDeriv_def, uncontrolledLieDeriv_def]
/-- `ctrlLieDeriv` is invariant under `neighborEmbed ∘ ctrlProjNeighbor` when `g i` uses `N i`. -/
theorem neighborEmbed_ctrlProjNeighbor_ctrlLieDeriv {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ}
    {F : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ} {N : Fin m → Finset (Fin m)} {i : Fin m}
    (hi : i ∈ N i) (hg : ∀ r, ∀ v ∈ (g i r).vars, v.1 ∈ N i) :
    neighborEmbed N i (ctrlProjNeighbor N i (ctrlLieDeriv V f g F i)) = ctrlLieDeriv V f g F i := by
  rw [ctrlLieDeriv_def, map_sum, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, map_add, map_add, map_add, map_add,
    neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hi,
    neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hi,
    neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hi,
    neighborEmbed_ctrlProjNeighbor_of_vars (hg r)]

end Subsystems

/-! ### 2. Control-Active Subsystem Set -/

section ControlActivation

variable {m : ℕ} {n : Fin m → ℕ}

/-- The control-active subsystem set `U^k`: subsystems with nonnegative uncontrolled Lie
derivative somewhere on `{V_i = ε_i^k, ∀ j ∈ N_i \ {i}, V_j ≤ ε_j^k}`. -/
def controlActivationSet (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (N : Fin m → Finset (Fin m)) (ε : Fin m → ℕ → ℝ) (k : ℕ) : Set (Fin m) :=
  {i : Fin m | ∃ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
    0 ≤ eval (x : (Σ j, Fin (n j)) → ℝ) (uncontrolledLieDeriv V f g i) ∧
    eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k ∧
    ∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k}

section
variable {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
  {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
  {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ}
  {N : Fin m → Finset (Fin m)} {ε : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m}

theorem controlActivationSet_def :
    controlActivationSet V f g N ε k = {i : Fin m | ∃ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      0 ≤ eval (x : (Σ j, Fin (n j)) → ℝ) (uncontrolledLieDeriv V f g i) ∧
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k ∧
      ∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k} := rfl

@[simp, grind =]
theorem mem_controlActivationSet_iff :
    i ∈ controlActivationSet V f g N ε k ↔ ∃ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      0 ≤ eval (x : (Σ j, Fin (n j)) → ℝ) (uncontrolledLieDeriv V f g i) ∧
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k ∧
      ∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k := Iff.rfl

/-- Subsystems outside `controlActivationSet` have strictly negative uncontrolled Lie derivative
everywhere on `{V_i = ε_i^k, ∀ j ∈ N_i \ {i}, V_j ≤ ε_j^k}`. -/
theorem notMem_controlActivationSet_iff :
    i ∉ controlActivationSet V f g N ε k ↔ ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
      (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
      eval (x : (Σ j, Fin (n j)) → ℝ) (uncontrolledLieDeriv V f g i) < 0 := by
  rw [mem_controlActivationSet_iff]; push Not
  refine forall_congr' fun x ↦ ⟨fun h hxi hxj ↦ ?_, fun h h0 hxi ↦ ?_⟩
  · by_contra hle
    obtain ⟨j, hj, hji, hjgt⟩ := h (not_lt.mp hle) hxi; exact hjgt.not_ge (hxj j hj hji)
  · by_contra hnot; push Not at hnot; exact (h hxi hnot).not_ge h0

/-- Local neighborhood characterization of `controlActivationSet` when `g i` has scope `N i`. -/
theorem mem_controlActivationSet_iff_neighbor
    (hi : i ∈ N i) (hg : ∀ r, ∀ v ∈ (g i r).vars, v.1 ∈ N i) :
    i ∈ controlActivationSet V f g N ε k ↔ ∃ y : EuclideanSpace ℝ (CtrlNeighborVar n N i),
        0 ≤ eval (y : CtrlNeighborVar n N i → ℝ)
          (ctrlProjNeighbor N i (uncontrolledLieDeriv V f g i)) ∧
        eval (y : CtrlNeighborVar n N i → ℝ)
          (ctrlProjNeighbor N i (ctrlEmbedSubsys i (V i))) = ε i k ∧
        ∀ j ∈ N i, j ≠ i → eval (y : CtrlNeighborVar n N i → ℝ)
          (ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j))) ≤ ε j k := by
  have hun : neighborEmbed N i (ctrlProjNeighbor N i (uncontrolledLieDeriv V f g i)) =
      uncontrolledLieDeriv V f g i := by
    simpa [ctrlLieDeriv_zero_eq_uncontrolledLieDeriv] using
      neighborEmbed_ctrlProjNeighbor_ctrlLieDeriv (F := fun _ _ ↦ 0) hi hg
  have hev : ∀ j ∈ N i, ∀ z : EuclideanSpace ℝ (CtrlNeighborVar n N i),
      eval (ctrlSubsys j (ctrlExtendNeighbor N i z) : Fin (n j) → ℝ) (V j) =
      eval (z : CtrlNeighborVar n N i → ℝ) (ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j))) :=
    fun j hj z ↦ by simpa [eval_ctrlEmbedSubsys] using
      (eval_ctrlExtendNeighbor_ctrlEmbedSubsys hj (z : CtrlNeighborVar n N i → ℝ) (V j))
  refine ⟨fun ⟨x, hx0, hxi, hxj⟩ ↦ ⟨ctrlSubsysNeighbor N i x, ?_, ?_, fun j hj hji ↦ ?_⟩,
    fun ⟨y, hy0, hyi, hyj⟩ ↦ ⟨ctrlExtendNeighbor N i y, ?_, ?_, fun j hj hji ↦ ?_⟩⟩
  · rwa [← eval_neighborEmbed, hun]
  · rw [← eval_neighborEmbed, neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hi,
      eval_ctrlEmbedSubsys]; exact hxi
  · rw [← eval_neighborEmbed, neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hj,
      eval_ctrlEmbedSubsys]; exact hxj j hj hji
  · rwa [← hun, eval_neighborEmbed, ctrlSubsysNeighbor_ctrlExtendNeighbor]
  · rwa [hev i hi y]
  · rw [hev j hj y]; exact hyj j hj hji
end
end ControlActivation

/-! ### 3. State-Feedback Control Condition, Quadratic Modules, and SOS Certificates -/

section ControlConditions

variable {m : ℕ} {n : Fin m → ℕ}

/-- Embed a single-subsystem polynomial feedback `F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ`
to a full subsystem family vanishing outside `i`. -/
noncomputable def singleSubsysFeedback (i : Fin m) (F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ) :
    ∀ j : Fin m, Fin (n j) → MvPolynomial (Fin (n j)) ℝ :=
  Function.update (fun j (_ : Fin (n j)) ↦ (0 : MvPolynomial (Fin (n j)) ℝ)) i F

@[simp]
theorem singleSubsysFeedback_self (i : Fin m) (F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ) :
    singleSubsysFeedback i F i = F := Function.update_self _ _ _

/-- Strict local feedback control condition for subsystem `i` at step `k`. -/
def IsControlStrictFeasible (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (N : Fin m → Finset (Fin m)) (ε : Fin m → ℕ → ℝ) (k : ℕ)
    (i : Fin m) (F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ) : Prop :=
  (∀ r : Fin (n i), eval 0 (F r) = 0) ∧ ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
    eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
    (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
    eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g (singleSubsysFeedback i F) i) < 0

/-- Sum-of-squares state-feedback control feasibility condition in the `∑ j ∈ N i, n j`
neighborhood variables with signed multiplier `ρ` and SOS neighbor multipliers `σ_j`. -/
def IsControlSOSFeasible (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (N : Fin m → Finset (Fin m))
    (ε : Fin m → ℕ → ℝ) (k : ℕ) (i : Fin m) (F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ) : Prop :=
  ∃ (ρ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
    (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ)
    (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ),
    IsSumSq s₀ ∧ (∀ j ∈ (N i).erase i, IsSumSq (σ j)) ∧ neighborEmbed N i s₀ =
      -ctrlLieDeriv V f g (singleSubsysFeedback i F) i -
        neighborEmbed N i ρ * (C (ε i k) - ctrlEmbedSubsys i (V i)) -
        ∑ j ∈ (N i).erase i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))

section
variable {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
  {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
  {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ}
  {N : Fin m → Finset (Fin m)} {ε : Fin m → ℕ → ℝ} {k : ℕ}
  {i : Fin m} {F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ}

theorem isControlStrictFeasible_def :
    IsControlStrictFeasible V f g N ε k i F = ((∀ r : Fin (n i), eval 0 (F r) = 0) ∧
      ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
        eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
        (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
        eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g (singleSubsysFeedback i F) i) < 0) :=
  rfl

theorem isControlSOSFeasible_def :
    IsControlSOSFeasible V f g N ε k i F = (∃ (ρ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ),
      IsSumSq s₀ ∧ (∀ j ∈ (N i).erase i, IsSumSq (σ j)) ∧ neighborEmbed N i s₀ =
        -ctrlLieDeriv V f g (singleSubsysFeedback i F) i -
          neighborEmbed N i ρ * (C (ε i k) - ctrlEmbedSubsys i (V i)) -
          ∑ j ∈ (N i).erase i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))) :=
  rfl

@[simp, grind =]
theorem isControlStrictFeasible_iff :
    IsControlStrictFeasible V f g N ε k i F ↔ (∀ r : Fin (n i), eval 0 (F r) = 0) ∧
      ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
        eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
        (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
        eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g (singleSubsysFeedback i F) i) < 0 :=
  Iff.rfl

@[simp, grind =]
theorem isControlSOSFeasible_iff :
    IsControlSOSFeasible V f g N ε k i F ↔ ∃ (ρ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ),
      IsSumSq s₀ ∧ (∀ j ∈ (N i).erase i, IsSumSq (σ j)) ∧ neighborEmbed N i s₀ =
        -ctrlLieDeriv V f g (singleSubsysFeedback i F) i -
          neighborEmbed N i ρ * (C (ε i k) - ctrlEmbedSubsys i (V i)) -
          ∑ j ∈ (N i).erase i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j)) :=
  Iff.rfl
end

/-- Uncontrolled step SOS feasibility condition for subsystem `i` at step `k`. -/
def IsUncontrolledStepSOSFeasible (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (N : Fin m → Finset (Fin m)) (ε : Fin m → ℕ → ℝ) (k : ℕ) (i : Fin m) : Prop :=
  ∃ (σ₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
    (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ)
    (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ),
    IsSumSq σ₀ ∧ IsSumSq s₀ ∧ (∀ j ∈ N i, IsSumSq (σ j)) ∧
    neighborEmbed N i s₀ = -uncontrolledLieDeriv V f g i -
      neighborEmbed N i σ₀ * (ctrlEmbedSubsys i (V i) - C (ε i (k + 1))) -
      ∑ j ∈ N i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))

@[simp, grind =]
theorem isUncontrolledStepSOSFeasible_iff {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
    {ε : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m} :
    IsUncontrolledStepSOSFeasible V f g N ε k i ↔
    ∃ (σ₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ) (σ : Fin m → MvPolynomial (CtrlNeighborVar n N
      i) ℝ) (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ), IsSumSq σ₀ ∧ IsSumSq s₀ ∧ (∀ j ∈ N i,
      IsSumSq (σ j)) ∧ neighborEmbed N i s₀ = -uncontrolledLieDeriv V f g i - neighborEmbed N i σ₀
      * (ctrlEmbedSubsys i (V i) - C (ε i (k + 1))) - ∑ j ∈ N i, neighborEmbed N i (σ j) *
      (C (ε j k) - ctrlEmbedSubsys j (V j)) := Iff.rfl

/-- Indexed quadratic-module generator family in `CtrlNeighborVar n N i` cutting out
`{V_i = ε_i^k, ∀ j ∈ N_i \ {i}, V_j ≤ ε_j^k}`. -/
noncomputable def controlQuadModGen (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (N : Fin m → Finset (Fin m)) (ε : Fin m → ℕ → ℝ) (k : ℕ) (i : Fin m) :
    Bool ⊕ {j : Fin m // j ∈ (N i).erase i} → MvPolynomial (CtrlNeighborVar n N i) ℝ
  | Sum.inl true => C (ε i k) - ctrlProjNeighbor N i (ctrlEmbedSubsys i (V i))
  | Sum.inl false => -(C (ε i k) - ctrlProjNeighbor N i (ctrlEmbedSubsys i (V i)))
  | Sum.inr ⟨j, _⟩ => C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j))

/-- Equivalence between quadratic-module membership and signed-multiplier SOS decompositions. -/
theorem mem_quadraticModuleClosure_controlQuadModGen_iff (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (N : Fin m → Finset (Fin m)) (ε : Fin m → ℕ → ℝ) (k : ℕ) (i : Fin m)
    (p : MvPolynomial (CtrlNeighborVar n N i) ℝ) :
    p ∈ AddSubmonoid.quadraticModuleClosure (Set.range (controlQuadModGen V N ε k i)) ↔
      ∃ (s₀ ρ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
        (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ),
        IsSumSq s₀ ∧ (∀ j ∈ (N i).erase i, IsSumSq (σ j)) ∧
        p = s₀ + ρ * (C (ε i k) - ctrlProjNeighbor N i (ctrlEmbedSubsys i (V i))) +
          ∑ j ∈ (N i).erase i,
            σ j * (C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j))) := by classical
  rw [AddSubmonoid.mem_quadraticModuleClosure_range_iff]
  let h_j (j : Fin m) := C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j))
  refine ⟨fun ⟨s₀, s, hs₀, hs, hp⟩ ↦ ?_, fun ⟨s₀, ρ, σ, hs₀, hσ, hp⟩ ↦ ?_⟩
  · refine ⟨s₀, s (Sum.inl true) - s (Sum.inl false),
      fun j ↦ if hj : j ∈ (N i).erase i then s (Sum.inr ⟨j, hj⟩) else 0,
      hs₀, fun j hj ↦ by simpa [hj] using hs (Sum.inr ⟨j, hj⟩), ?_⟩
    rw [hp, Fintype.sum_sum_type, Fintype.sum_bool]
    have hsum_eq : ∑ a₂ : {j : Fin m // j ∈ (N i).erase i},
        s (Sum.inr a₂) * controlQuadModGen V N ε k i (Sum.inr a₂) = ∑ j ∈ (N i).erase i,
          (if hj : j ∈ (N i).erase i then s (Sum.inr ⟨j, hj⟩) else 0) * h_j j := by
      rw [← Finset.sum_coe_sort ((N i).erase i) fun j ↦
        (if hj : j ∈ (N i).erase i then s (Sum.inr ⟨j, hj⟩) else 0) * h_j j]
      exact Fintype.sum_congr _ _ fun x ↦ by simp [controlQuadModGen, h_j, x.2]
    rw [hsum_eq]; dsimp [controlQuadModGen]; change p = _ at hp; dsimp [h_j] at *; ring
  · have hhalf : (C (1 / 2 : ℝ) : MvPolynomial (CtrlNeighborVar n N i) ℝ) ^ 2 * 4 = 1 := by
      rw [← map_ofNat C 4, ← map_pow, ← map_mul]; norm_num
    have hsplit : (C (1 / 2 : ℝ) * (ρ + 1)) ^ 2 - (C (1 / 2 : ℝ) * (ρ - 1)) ^ 2 = ρ := by
      linear_combination ρ * hhalf
    let s : Bool ⊕ {j : Fin m // j ∈ (N i).erase i} → MvPolynomial (CtrlNeighborVar n N i) ℝ
      | Sum.inl true => (C (1 / 2 : ℝ) * (ρ + 1)) ^ 2
      | Sum.inl false => (C (1 / 2 : ℝ) * (ρ - 1)) ^ 2
      | Sum.inr ⟨j, _⟩ => σ j
    refine ⟨s₀, s, hs₀, fun a ↦ ?_, ?_⟩
    · rcases a with b | ⟨j, hj⟩
      · cases b <;> exact (IsSquare.sq _).isSumSq
      · exact hσ j hj
    rw [hp, Fintype.sum_sum_type, Fintype.sum_bool]; dsimp [controlQuadModGen, s]
    rw [show ∑ a ∈ ((N i).erase i).attach, σ a.1 * h_j a.1 =
      ∑ j ∈ (N i).erase i, σ j * h_j j from Finset.sum_attach ((N i).erase i) (fun j ↦ σ j * h_j j)]
    linear_combination -h_j i * hsplit
private lemma eval_control_shell_sos_bound {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {N : Fin m → Finset (Fin m)} {ε : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m}
    {P : MvPolynomial (Σ j, Fin (n j)) ℝ} {ρ s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ}
    {σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ}
    (hs₀ : IsSumSq s₀) (hσ : ∀ j ∈ (N i).erase i, IsSumSq (σ j))
    (heq : neighborEmbed N i s₀ = -P - neighborEmbed N i ρ * (C (ε i k) - ctrlEmbedSubsys i (V i)) -
      ∑ j ∈ (N i).erase i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j)))
    {x : EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hxi : eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k)
    (hxj : ∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) :
    eval (x : (Σ j, Fin (n j)) → ℝ) P ≤ 0 := by
  have hmem := isSumSq_eval_nonneg (isSumSq_neighborEmbed N i hs₀) (x : (Σ j, Fin (n j)) → ℝ)
  rw [heq, map_sub, map_sub, map_neg, map_mul, map_sub, eval_C, eval_ctrlEmbedSubsys, hxi,
    sub_self, mul_zero, sub_zero, map_sum] at hmem
  have hsum : 0 ≤ ∑ j ∈ (N i).erase i, eval (x : (Σ j, Fin (n j)) → ℝ)
      (neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))) :=
    Finset.sum_nonneg fun j hj ↦ by
      rw [map_mul, map_sub, eval_C, eval_ctrlEmbedSubsys]
      exact mul_nonneg (isSumSq_eval_nonneg (isSumSq_neighborEmbed N i (hσ j hj)) _)
        (sub_nonneg.mpr (hxj j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)))
  linarith
private lemma eval_step_sos_bound {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {N : Fin m → Finset (Fin m)} {ε : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m}
    {P : MvPolynomial (Σ j, Fin (n j)) ℝ} {σ₀ s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ}
    {σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ}
    (hσ₀ : IsSumSq σ₀) (hs₀ : IsSumSq s₀) (hσ : ∀ j ∈ N i, IsSumSq (σ j))
    (heq : neighborEmbed N i s₀ = -P -
      neighborEmbed N i σ₀ * (ctrlEmbedSubsys i (V i) - C (ε i (k + 1))) -
      ∑ j ∈ N i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j)))
    {x : EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hlo : ε i (k + 1) ≤ eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i))
    (hhi : ∀ j ∈ N i, eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) :
    eval (x : (Σ j, Fin (n j)) → ℝ) P ≤ 0 := by
  have hmem := isSumSq_eval_nonneg (isSumSq_neighborEmbed N i hs₀) (x : (Σ j, Fin (n j)) → ℝ)
  rw [heq, map_sub, map_sub, map_neg, map_mul, map_sub, eval_C, eval_ctrlEmbedSubsys,
    map_sum] at hmem
  have hsum : 0 ≤ ∑ j ∈ N i, eval (x : (Σ j, Fin (n j)) → ℝ)
      (neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))) :=
    Finset.sum_nonneg fun j hj ↦ by
      rw [map_mul, map_sub, eval_C, eval_ctrlEmbedSubsys]
      exact mul_nonneg (isSumSq_eval_nonneg (isSumSq_neighborEmbed N i (hσ j hj)) _)
        (sub_nonneg.mpr (hhi j hj))
  linarith [mul_nonneg (isSumSq_eval_nonneg (isSumSq_neighborEmbed N i hσ₀)
    (x : (Σ j, Fin (n j)) → ℝ)) (sub_nonneg.mpr hlo)]

section
variable {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
  {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
  {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ}
  {N : Fin m → Finset (Fin m)} {ε : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m}

/-- Soundness of `IsControlSOSFeasible` on `{V_i = ε_i^k, ∀ j ∈ N_i \ {i}, V_j ≤ ε_j^k}`. -/
theorem eval_ctrlLieDeriv_nonpos_of_isControlSOSFeasible
    {F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ} (hsos : IsControlSOSFeasible V f g N ε k i F)
    {x : EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hxi : eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k)
    (hxj : ∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) :
    eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g (singleSubsysFeedback i F) i) ≤ 0 := by
  obtain ⟨ρ, σ, s₀, hs₀, hσ, heq⟩ := hsos; exact eval_control_shell_sos_bound hs₀ hσ heq hxi hxj

/-- Margin soundness of the control SOS condition yielding `IsControlStrictFeasible`. -/
theorem isControlStrictFeasible_of_sos_margin
    {F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ} (hF0 : ∀ r : Fin (n i), eval 0 (F r) = 0)
    {φ : MvPolynomial (Σ j, Fin (n j)) ℝ} (hφ : ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
      (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
      0 < eval (x : (Σ j, Fin (n j)) → ℝ) φ)
    (hsos : ∃ (ρ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ),
      IsSumSq s₀ ∧ (∀ j ∈ (N i).erase i, IsSumSq (σ j)) ∧ neighborEmbed N i s₀ =
        -ctrlLieDeriv V f g (singleSubsysFeedback i F) i - φ -
          neighborEmbed N i ρ * (C (ε i k) - ctrlEmbedSubsys i (V i)) -
          ∑ j ∈ (N i).erase i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))) :
    IsControlStrictFeasible V f g N ε k i F := by
  refine ⟨hF0, fun x hxi hxj ↦ ?_⟩; obtain ⟨ρ, σ, s₀, hs₀, hσ, heq⟩ := hsos
  have hle := eval_control_shell_sos_bound
    (P := ctrlLieDeriv V f g (singleSubsysFeedback i F) i + φ) (ρ := ρ)
    hs₀ hσ (by rw [heq]; ring) hxi hxj
  rw [map_add] at hle; linarith [hφ x hxi hxj]

/-- **Putinar sufficiency for the control SOS condition** given a compact quadratic-module
certificate `u`. -/
theorem isControlSOSFeasible_of_strictInequality_of_compact_certificate
    {F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ} (hi : i ∈ N i)
    (hg : ∀ r, ∀ v ∈ (g i r).vars, v.1 ∈ N i) {u : MvPolynomial (CtrlNeighborVar n N i) ℝ}
    (hu : u ∈ AddSubmonoid.quadraticModuleClosure (Set.range (controlQuadModGen V N ε k i)))
    (hcomp : IsCompact (basicClosedSet {u}))
    (hstrict : IsControlStrictFeasible V f g N ε k i F) :
    IsControlSOSFeasible V f g N ε k i F := by
  let p_loc := -ctrlProjNeighbor N i (ctrlLieDeriv V f g (singleSubsysFeedback i F) i)
  have hp_pos : ∀ y ∈ basicClosedSet (Set.range (controlQuadModGen V N ε k i)),
      0 < eval y p_loc := fun y hy ↦ by
    rw [mem_basicClosedSet_iff] at hy
    have hxi : eval (ctrlSubsys i (ctrlExtendNeighbor N i (WithLp.toLp 2 y)) : Fin (n i) → ℝ)
        (V i) = ε i k := by
      have h1 := hy _ ⟨Sum.inl true, rfl⟩; have h2 := hy _ ⟨Sum.inl false, rfl⟩
      dsimp [controlQuadModGen] at h1 h2; rw [map_neg] at h2; rw [map_sub, eval_C] at h1 h2
      rw [eval_ctrlExtendNeighbor_ctrlEmbedSubsys hi y (V i)]; linarith
    have hxj : ∀ j ∈ N i, j ≠ i →
        eval (ctrlSubsys j (ctrlExtendNeighbor N i (WithLp.toLp 2 y)) : Fin (n j) → ℝ) (V j) ≤
          ε j k := fun j hj hji ↦ by
      have hj0 := hy _ ⟨Sum.inr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩, rfl⟩
      dsimp [controlQuadModGen] at hj0; rw [map_sub, eval_C] at hj0
      rw [eval_ctrlExtendNeighbor_ctrlEmbedSubsys hj y (V j)]; linarith
    have hlt := hstrict.2 (ctrlExtendNeighbor N i (WithLp.toLp 2 y)) hxi hxj
    have hloc_eq := eval_ctrlExtendNeighbor_neighborEmbed N i y
      (ctrlProjNeighbor N i (ctrlLieDeriv V f g (singleSubsysFeedback i F) i))
    rw [neighborEmbed_ctrlProjNeighbor_ctrlLieDeriv hi hg] at hloc_eq
    dsimp [p_loc]; rw [map_neg, ← hloc_eq]; linarith
  obtain ⟨s₀, ρ, σ, hs₀, hσ, hrepr⟩ :=
    (mem_quadraticModuleClosure_controlQuadModGen_iff V N ε k i p_loc).mp
      (mem_quadraticModuleClosure_of_compact_certificate hu hcomp hp_pos)
  refine ⟨ρ, σ, s₀, hs₀, hσ, ?_⟩
  have hC_emb (r : ℝ) : neighborEmbed (n := n) N i (C r) = C r := by simp [neighborEmbed_def]
  rw [show neighborEmbed N i s₀ = neighborEmbed N i (p_loc -
      ρ * (C (ε i k) - ctrlProjNeighbor N i (ctrlEmbedSubsys i (V i))) -
      ∑ j ∈ (N i).erase i, σ j * (C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j)))) by
        congr 1; linear_combination -hrepr,
    map_sub, map_sub, map_mul, map_sub, hC_emb, neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hi,
    map_sum, show neighborEmbed N i p_loc = -ctrlLieDeriv V f g (singleSubsysFeedback i F) i by
      dsimp [p_loc]; rw [map_neg, neighborEmbed_ctrlProjNeighbor_ctrlLieDeriv hi hg],
    Finset.sum_congr rfl fun j hj ↦ by rw [map_mul, map_sub, hC_emb,
      neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys (Finset.mem_of_mem_erase hj)]]
/-- **Coercive-sublevel Putinar sufficiency**: if each `V j` (`j ∈ N i`) dominates a globally
nonnegative `φ j` (`V j - φ j ∈ Σ`) with compact `{φ j ≤ ∑ l ∈ N i, ε l k}`, any strict
feedback controller admits a control SOS certificate `IsControlSOSFeasible`. -/
theorem isControlSOSFeasible_of_strictInequality_of_sublevel_compact
    {F : Fin (n i) → MvPolynomial (Fin (n i)) ℝ} (hi : i ∈ N i)
    (hg : ∀ r, ∀ v ∈ (g i r).vars, v.1 ∈ N i)
    {φ : ∀ j, MvPolynomial (Fin (n j)) ℝ} (hφ_sos : ∀ j ∈ N i, IsSumSq (V j - φ j))
    (hφ_nonneg : ∀ j ∈ N i, ∀ y : Fin (n j) → ℝ, 0 ≤ eval y (φ j))
    (hφ_comp : ∀ j ∈ N i, IsCompact {y : Fin (n j) → ℝ | eval y (φ j) ≤ ∑ l ∈ N i, ε l k})
    (hstrict : IsControlStrictFeasible V f g N ε k i F) :
    IsControlSOSFeasible V f g N ε k i F := by classical
  let s₀ := ∑ j ∈ N i, ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j - φ j))
  have hs₀ : IsSumSq s₀ := Finset.sum_induction _ IsSumSq (fun _ _ ha hb ↦ ha.add hb) .zero
    fun j hj ↦ by rw [isSumSq_iff_isSumSq_neighborEmbed N i]; simpa
      [neighborEmbed_ctrlProjNeighbor_ctrlEmbedSubsys hj] using
      isSumSq_map_ringHom (ctrlEmbedSubsys j) (hφ_sos j hj)
  let u := s₀ + (C (ε i k) - ctrlProjNeighbor N i (ctrlEmbedSubsys i (V i))) +
    ∑ j ∈ (N i).erase i, (C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j)))
  have hu_mem : u ∈ AddSubmonoid.quadraticModuleClosure
      (Set.range (controlQuadModGen V N ε k i)) :=
    (mem_quadraticModuleClosure_controlQuadModGen_iff V N ε k i u).mpr
      ⟨s₀, 1, fun _ ↦ 1, hs₀, fun _ _ ↦ .one, by simp [u]⟩
  have hu_eq : u = C (∑ l ∈ N i, ε l k) -
      ∑ j ∈ N i, ctrlProjNeighbor N i (ctrlEmbedSubsys j (φ j)) := by
    have hsplit := (Finset.add_sum_erase (N i)
      (fun j ↦ C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j))) hi).symm
    calc u = s₀ + ∑ j ∈ N i, (C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (V j))) := by
          dsimp [u]; rw [hsplit, add_assoc]
      _ = ∑ j ∈ N i, (C (ε j k) - ctrlProjNeighbor N i (ctrlEmbedSubsys j (φ j))) := by
          dsimp [s₀]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, map_sub]; ring
      _ = C (∑ l ∈ N i, ε l k) - ∑ j ∈ N i, ctrlProjNeighbor N i (ctrlEmbedSubsys j (φ j)) := by
          rw [Finset.sum_sub_distrib, map_sum]
  have hcomp_u : IsCompact (basicClosedSet {u}) := by
    choose R hR using fun j : {j // j ∈ N i} ↦ (hφ_comp j.1 j.2).isBounded.exists_norm_le
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun v : CtrlNeighborVar n N i ↦
        isCompact_Icc (a := -max (R v.1) 0) (b := max (R v.1) 0))
      (isClosed_basicClosedSet {u}) fun y hy v _ ↦ ?_
    have hyu : 0 ≤ eval y u := hy u (Set.mem_singleton u)
    rw [hu_eq, map_sub, eval_C, map_sum] at hyu
    let yj : Fin (n v.1.1) → ℝ := fun r ↦ y ⟨v.1, r⟩
    have hev_j (j : {j // j ∈ N i}) : eval y (ctrlProjNeighbor N i (ctrlEmbedSubsys j.1 (φ j.1))) =
        eval (fun r ↦ y ⟨j, r⟩) (φ j.1) := by
      rw [← eval_ctrlExtendNeighbor_ctrlEmbedSubsys j.2 y (φ j.1)]
      exact congrArg (eval · (φ j.1)) (funext fun r ↦ ctrlSubsys_ctrlExtendNeighbor_of_mem j.2 _ r)
    have hterm_le : eval yj (φ v.1.1) ≤ ∑ j ∈ N i,
        eval y (ctrlProjNeighbor N i (ctrlEmbedSubsys j (φ j))) :=
      (hev_j v.1).symm.le.trans <| Finset.single_le_sum (f := fun j ↦
        eval y (ctrlProjNeighbor N i (ctrlEmbedSubsys j (φ j)))) (fun j hj ↦ by
        rw [hev_j ⟨j, hj⟩]; exact hφ_nonneg j hj (fun r ↦ y ⟨⟨j, hj⟩, r⟩)) v.1.2
    exact abs_le.mp ((norm_le_pi_norm yj v.2).trans
      ((hR v.1 yj (hterm_le.trans (sub_nonneg.mp hyu))).trans (le_max_left _ _)))
  exact isControlSOSFeasible_of_strictInequality_of_compact_certificate hi hg hu_mem hcomp_u hstrict
/-- Strict uncontrolled boundary dissipation excludes subsystem `i` from `controlActivationSet`. -/
theorem notMem_controlActivationSet_of_strict_descent
    (hneg : ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
      (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
      eval (x : (Σ j, Fin (n j)) → ℝ) (uncontrolledLieDeriv V f g i) < 0) :
    i ∉ controlActivationSet V f g N ε k := notMem_controlActivationSet_iff.mpr hneg
/-- Margin SOS certificate proving `i ∉ controlActivationSet V f g N ε k`. -/
theorem notMem_controlActivationSet_of_isUncontrolledStepSOSFeasible_margin
    (hstep : ε i (k + 1) ≤ ε i k) {φ : MvPolynomial (Σ j, Fin (n j)) ℝ}
    (hφ : ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
      (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
      0 < eval (x : (Σ j, Fin (n j)) → ℝ) φ)
    (hsos : ∃ (σ₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ)
      (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ),
      IsSumSq σ₀ ∧ IsSumSq s₀ ∧ (∀ j ∈ N i, IsSumSq (σ j)) ∧
      neighborEmbed N i s₀ = -uncontrolledLieDeriv V f g i - φ -
        neighborEmbed N i σ₀ * (ctrlEmbedSubsys i (V i) - C (ε i (k + 1))) -
        ∑ j ∈ N i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))) :
    i ∉ controlActivationSet V f g N ε k := by
  refine notMem_controlActivationSet_of_strict_descent fun x hxi hxj ↦ ?_
  obtain ⟨σ₀, σ, s₀, hσ₀, hs₀, hσ, heq⟩ := hsos
  have hle := eval_step_sos_bound (P := uncontrolledLieDeriv V f g i + φ) hσ₀ hs₀ hσ
    (by rw [heq]; ring) (hstep.trans_eq hxi.symm)
    fun j hj ↦ (eq_or_ne j i).elim (fun h ↦ h ▸ hxi.le) (hxj j hj)
  rw [map_add] at hle; linarith [hφ x hxi hxj]
/-- Outside `controlActivationSet`, `F = 0` already satisfies `IsControlStrictFeasible`. -/
theorem isControlStrictFeasible_zero_of_notMem
    (hnot : i ∉ controlActivationSet V f g N ε k) :
    IsControlStrictFeasible V f g N ε k i (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ by simp, fun x hxi hxj ↦ ?_⟩
  rw [show singleSubsysFeedback i (fun _ ↦ (0 : MvPolynomial (Fin (n i)) ℝ)) = fun _ _ ↦ 0 by
    ext j r; dsimp [singleSubsysFeedback]; by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h], ctrlLieDeriv_zero_eq_uncontrolledLieDeriv]
  exact notMem_controlActivationSet_iff.mp hnot x hxi hxj
end
end ControlConditions

/-! ### 4. Controlled Step Iteration, Closed-Loop Dynamics, and Asymptotic Stability -/

section ClosedLoopStability
variable {m : ℕ} {n : Fin m → ℕ}

/-- The `k`-th annular domain `D_i^k`: `ε_i^{k+1} ≤ V_i ≤ ε_i^k`, `∀ j ≠ i, V_j ≤ ε_j^k`. -/
def ctrlAnnularDomain (V : ∀ i, MvPolynomial (Fin (n i)) ℝ) (ε : Fin m → ℕ → ℝ) (i : Fin m)
    (k : ℕ) : Set (EuclideanSpace ℝ (Σ j, Fin (n j))) :=
  {x | ε i (k + 1) ≤ eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ∧
    eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ≤ ε i k ∧
    ∀ j : Fin m, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k}

@[simp, grind =]
theorem mem_ctrlAnnularDomain_iff {V : ∀ i, MvPolynomial (Fin (n i)) ℝ} {ε : Fin m → ℕ → ℝ}
    {i : Fin m} {k : ℕ} {x : EuclideanSpace ℝ (Σ j, Fin (n j))} :
    x ∈ ctrlAnnularDomain V ε i k ↔ ε i (k + 1) ≤ eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ∧
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ≤ ε i k ∧
      ∀ j : Fin m, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k := Iff.rfl

/-- The joint sublevel domain `{x | ∀ i, V_i(x_i) ≤ ε_i^k}`. -/
def ctrlSublevelDomain (V : ∀ i, MvPolynomial (Fin (n i)) ℝ) (ε : Fin m → ℕ → ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Σ j, Fin (n j))) :=
  {x | ∀ i : Fin m, eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ≤ ε i k}

@[simp, grind =]
theorem mem_ctrlSublevelDomain_iff {V : ∀ i, MvPolynomial (Fin (n i)) ℝ} {ε : Fin m → ℕ → ℝ}
    {k : ℕ} {x : EuclideanSpace ℝ (Σ j, Fin (n j))} : x ∈ ctrlSublevelDomain V ε k ↔
      ∀ i : Fin m, eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ≤ ε i k := Iff.rfl
private lemma continuous_eval_poly {τ : Type*} [Finite τ] (p : MvPolynomial τ ℝ) :
    Continuous (fun y : τ → ℝ ↦ eval y p) := by
  have := Fintype.ofFinite τ
  exact continuous_iff_continuousAt.mpr fun y ↦ (p.hasFDerivAt_eval y).continuousAt
private lemma continuous_eval_ctrlSubsys {i : Fin m} (p : MvPolynomial (Fin (n i)) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Σ j, Fin (n j)) ↦
      eval (ctrlSubsys i x : Fin (n i) → ℝ) p) :=
  ((continuous_eval_poly (ctrlEmbedSubsys i p)).comp
    (EuclideanSpace.equiv (Σ j, Fin (n j)) ℝ).continuous).congr fun x ↦
      eval_ctrlEmbedSubsys i x p
private theorem isClosed_ctrlSublevelDomain (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (ε : Fin m → ℕ → ℝ) (k : ℕ) : IsClosed (ctrlSublevelDomain V ε k) := by
  rw [show ctrlSublevelDomain V ε k = ⋂ i, {x | eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ≤ ε i k}
    by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_eval_ctrlSubsys (V i)) continuous_const
private theorem isClosed_ctrlAnnularDomain (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (ε : Fin m → ℕ → ℝ) (i : Fin m) (k : ℕ) : IsClosed (ctrlAnnularDomain V ε i k) := by
  rw [show ctrlAnnularDomain V ε i k =
      {x | ε i (k + 1) ≤ eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i)} ∩
        ({x | eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ≤ ε i k} ∩
          ⋂ j, ⋂ _ : j ≠ i, {x | eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k}) by
    ext x; simp]
  exact (isClosed_le continuous_const (continuous_eval_ctrlSubsys (V i))).inter
    ((isClosed_le (continuous_eval_ctrlSubsys (V i)) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_eval_ctrlSubsys (V j)) continuous_const))
private lemma norm_sq_euclideanSpace_eq {σ : Type*} [Fintype σ] (x : EuclideanSpace ℝ σ) :
    ‖x‖ ^ 2 = ∑ s : σ, (x s) ^ 2 := by
  let y : PiLp 2 (fun _ : σ ↦ ℝ) := x
  have h : ‖y‖ ^ 2 = ∑ s : σ, ‖y s‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Compactness of `ctrlSublevelDomain V ε k` from compactness of each subsystem sublevel set. -/
theorem isCompact_ctrlSublevelDomain {V : ∀ i, MvPolynomial (Fin (n i)) ℝ} {ε : Fin m → ℕ → ℝ}
    {k : ℕ} (hcomp : ∀ i : Fin m,
      IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval (y : Fin (n i) → ℝ) (V i) ≤ ε i k}) :
    IsCompact (ctrlSublevelDomain V ε k) := by
  choose R hR using fun i : Fin m ↦ (hcomp i).isBounded.exists_norm_le
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall 0 (Real.sqrt (∑ i : Fin m, (max (R i) 0) ^ 2)))
    (isClosed_ctrlSublevelDomain V ε k) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_euclideanSpace_eq, Fintype.sum_sigma]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : ‖ctrlSubsys i x‖ ^ 2 = ∑ r : Fin (n i), (x ⟨i, r⟩) ^ 2 :=
    norm_sq_euclideanSpace_eq (ctrlSubsys i x)
  rw [← hsub]
  exact sq_le_sq' (by linarith [norm_nonneg (ctrlSubsys i x), le_max_right (R i) 0])
    ((hR i _ (hx i)).trans (le_max_left _ _))

/-- Active feedback selector at step `k`: `F k i` if `i ∈ controlActivationSet`, else `0`. -/
noncomputable def effectiveFeedback (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (N : Fin m → Finset (Fin m))
    (ε : Fin m → ℕ → ℝ) (F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ) (k : ℕ)
    (i : Fin m) : Fin (n i) → MvPolynomial (Fin (n i)) ℝ :=
  let _ := Classical.propDecidable; if i ∈ controlActivationSet V f g N ε k then F k i else 0

/-- Simplification of `effectiveFeedback` on active subsystems. -/
theorem effectiveFeedback_of_mem {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
    {ε : Fin m → ℕ → ℝ} {F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ} {k : ℕ} {i : Fin m}
    (hi : i ∈ controlActivationSet V f g N ε k) :
    effectiveFeedback V f g N ε F k i = F k i := by classical exact ite_eq_left hi
/-- Simplification of `effectiveFeedback` on inactive subsystems. -/
theorem effectiveFeedback_of_notMem {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
    {ε : Fin m → ℕ → ℝ} {F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ} {k : ℕ} {i : Fin m}
    (hi : i ∉ controlActivationSet V f g N ε k) :
    effectiveFeedback V f g N ε F k i = 0 := by classical exact ite_eq_right hi

/-- Controlled subsystem vector-field polynomials at step `k`. -/
noncomputable def controlledSubsystemDyn (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (N : Fin m → Finset (Fin m))
    (ε : Fin m → ℕ → ℝ) (F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ) (k : ℕ)
    (i : Fin m) (r : Fin (n i)) : MvPolynomial (Σ j, Fin (n j)) ℝ :=
  ctrlEmbedSubsys i (f i r) + g i r + ctrlEmbedSubsys i (effectiveFeedback V f g N ε F k i r)
/-- Global closed-loop polynomial vector field induced by subsystem feedback `K`. -/
noncomputable def closedLoopControlledField (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (K : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) : EuclideanSpace ℝ (Σ j, Fin (n j)) :=
  WithLp.toLp 2 (fun v : Σ j, Fin (n j) ↦
    eval (ctrlSubsys v.1 x : Fin (n v.1) → ℝ) (f v.1 v.2) +
      eval (x : (Σ j, Fin (n j)) → ℝ) (g v.1 v.2) +
      eval (ctrlSubsys v.1 x : Fin (n v.1) → ℝ) (K v.1 v.2))
@[simp, grind =]
theorem closedLoopControlledField_apply (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (K : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) (v : Σ j, Fin (n j)) :
    closedLoopControlledField f g K x v = eval (ctrlSubsys v.1 x : Fin (n v.1) → ℝ) (f v.1 v.2) +
      eval (x : (Σ j, Fin (n j)) → ℝ) (g v.1 v.2) +
      eval (ctrlSubsys v.1 x : Fin (n v.1) → ℝ) (K v.1 v.2) := rfl
/-- Step-3 controlled SOS stability condition on `ctrlAnnularDomain V ε i k`. -/
def IsControlledStepSOSFeasible (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (N : Fin m → Finset (Fin m))
    (ε : Fin m → ℕ → ℝ) (k : ℕ) (F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (i : Fin m) : Prop := ∃ (σ₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ)
    (σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ)
    (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ),
    IsSumSq σ₀ ∧ IsSumSq s₀ ∧ (∀ j ∈ N i, IsSumSq (σ j)) ∧
    neighborEmbed N i s₀ = -ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i -
      neighborEmbed N i σ₀ * (ctrlEmbedSubsys i (V i) - C (ε i (k + 1))) -
      ∑ j ∈ N i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))
@[simp, grind =]
theorem isControlledStepSOSFeasible_iff {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
    {ε : Fin m → ℕ → ℝ} {k : ℕ} {F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {i : Fin m} : IsControlledStepSOSFeasible V f g N ε k F i ↔
    ∃ (σ₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ) (σ : Fin m → MvPolynomial (CtrlNeighborVar n N
      i) ℝ) (s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ), IsSumSq σ₀ ∧ IsSumSq s₀ ∧ (∀ j ∈ N i,
      IsSumSq (σ j)) ∧ neighborEmbed N i s₀ = -ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k)
      i - neighborEmbed N i σ₀ * (ctrlEmbedSubsys i (V i) - C (ε i (k + 1))) -
      ∑ j ∈ N i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j)) := Iff.rfl
section
variable {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
  {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
  {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
  {ε : Fin m → ℕ → ℝ} {k : ℕ} {F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ} {i : Fin m}

/-- Soundness of `IsControlledStepSOSFeasible` on `ctrlAnnularDomain V ε i k`. -/
theorem eval_ctrlLieDeriv_nonpos_of_isControlledStepSOSFeasible
    (hsos : IsControlledStepSOSFeasible V f g N ε k F i)
    {x : EuclideanSpace ℝ (Σ j, Fin (n j))} (hx : x ∈ ctrlAnnularDomain V ε i k) :
    eval (x : (Σ j, Fin (n j)) → ℝ)
      (ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i) ≤ 0 := by
  obtain ⟨_, _, _, hσ₀, hs₀, hσ, heq⟩ := hsos
  exact eval_step_sos_bound hσ₀ hs₀ hσ heq hx.1 fun j _ ↦
    (eq_or_ne j i).elim (fun h ↦ h ▸ hx.2.1) (hx.2.2 j)

/-- **Stagewise strict descent theorem** combining activation-set filtering, strict control on
active subsystems, and step-3 annular descent. -/
theorem stagewise_strict_descent (hact : i ∈ controlActivationSet V f g N ε k →
      IsControlStrictFeasible V f g N ε k i (F k i))
    (hann : ∀ x ∈ ctrlAnnularDomain V ε i k, eval (x : (Σ j, Fin (n j)) → ℝ)
      (ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i) < 0) :
    (∀ r : Fin (n i), eval 0 (effectiveFeedback V f g N ε F k i r) = 0) ∧
      (∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
        eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) = ε i k →
        (∀ j ∈ N i, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
        eval (x : (Σ j, Fin (n j)) → ℝ)
          (ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i) < 0) ∧
      (∀ x ∈ ctrlAnnularDomain V ε i k, eval (x : (Σ j, Fin (n j)) → ℝ)
        (ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i) < 0) := by classical
  refine ⟨fun r ↦ ?_, fun x hxi hxj ↦ ?_, hann⟩
  · by_cases hi : i ∈ controlActivationSet V f g N ε k
    · simp only [effectiveFeedback, ite_eq_left hi]; exact (hact hi).1 r
    · simp [effectiveFeedback, hi]
  · by_cases hi : i ∈ controlActivationSet V f g N ε k
    · rw [show ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i =
        ctrlLieDeriv V f g (singleSubsysFeedback i (F k i)) i by
          simp only [ctrlLieDeriv_def, effectiveFeedback, ite_eq_left hi,
            singleSubsysFeedback_self]]
      exact (hact hi).2 x hxi hxj
    · rw [show ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i =
        uncontrolledLieDeriv V f g i by
          simp [ctrlLieDeriv_def, uncontrolledLieDeriv_def, effectiveFeedback, hi]]
      exact notMem_controlActivationSet_iff.mp hi x hxi hxj
end
private lemma hasDerivWithinAt_eval_ctrlSubsys {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ}
    {K : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))} {v : EuclideanSpace ℝ (Σ j, Fin (n j))}
    {t : ℝ} {S : Set ℝ} (hx : HasDerivWithinAt x v S t) (i : Fin m)
    (hv : ∀ r : Fin (n i), v ⟨i, r⟩ = eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (f i r) +
      eval (x t : (Σ j, Fin (n j)) → ℝ) (g i r) +
      eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (K i r)) :
    HasDerivWithinAt (fun s ↦ eval (ctrlSubsys i (x s) : Fin (n i) → ℝ) (V i))
      (eval (x t : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g K i)) S t := by
  let L := ((V i).hasFDerivAt_eval (EuclideanSpace.equiv (Fin (n i)) ℝ (ctrlSubsys i (x t)))).comp
    (ctrlSubsys i (x t)) (EuclideanSpace.equiv (Fin (n i)) ℝ).hasFDerivAt
  refine ((L.comp (x t) (hasFDerivAt_ctrlSubsys i (x t))).comp_hasDerivWithinAt t hx).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_continuousLinearEquiv, smul_eq_mul, ctrlSubsysCLM_apply, ctrlSubsys_apply,
    eval_ctrlLieDeriv]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hv r]
private lemma neg_right_deriv_lt_eventually {φ : ℝ → ℝ} {d s₀ : ℝ}
    (hφ : HasDerivWithinAt φ d (Ici s₀) s₀) (hd : d < 0) :
    ∃ δ > 0, ∀ u ∈ Ioo s₀ (s₀ + δ), φ u < φ s₀ := by
  have hslope : Tendsto (slope φ s₀) (𝓝[>] s₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono s₀ fun _ (h : s₀ < _) ↦ ⟨h.le, h.ne'⟩)
  obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (-d) (neg_pos.mpr hd)
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have h1 := hlt hu.1 (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2])
  rw [Real.dist_eq] at h1; have hneg : slope φ s₀ u < 0 := by linarith [(abs_lt.mp h1).2]
  rw [slope_def_field] at hneg
  exact (div_neg_iff.mp hneg).elim (fun h ↦ absurd h.2 (sub_pos.mpr hu.1).asymm)
    fun h ↦ by linarith [h.1]
private lemma barrier_le_of_neg_right_deriv_Icc {φ : Fin m → ℝ → ℝ} {B : Fin m → ℝ} {a T : ℝ}
    (hcont : ∀ j, ContinuousOn (φ j) (Icc a T)) (hinit : ∀ j, φ j a ≤ B j)
    (hdrop : ∀ s ∈ Ico a T, ∀ j : Fin m,
      (∀ l, φ l s ≤ B l) → φ j s = B j → ∃ δ > 0, ∀ u ∈ Ioo s (s + δ), φ j u < B j) :
    ∀ t ∈ Icc a T, ∀ j : Fin m, φ j t ≤ B j := by
  by_contra hnot; push Not at hnot; obtain ⟨t, ht, j₀, hj₀⟩ := hnot
  let S : Set ℝ := {s ∈ Icc a t | ∃ j : Fin m, B j < φ j s}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, j₀, hj₀⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf S; have has₀ : a ≤ s₀ := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have hs₀t : s₀ ≤ t := csInf_le hS_bdd ⟨⟨ht.1, le_rfl⟩, j₀, hj₀⟩
  have hle_s₀ : ∀ l : Fin m, φ l s₀ ≤ B l := fun l ↦ by
    cases eq_or_lt_of_le has₀ with
    | inl heq => simpa [← heq] using hinit l
    | inr hlt =>
      have : (𝓝[Ico a s₀] s₀).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
      have hcont_at : ContinuousWithinAt (φ l) (Ico a s₀) s₀ := (hcont l s₀
        ⟨has₀, hs₀t.trans ht.2⟩).mono fun _ hs ↦ ⟨hs.1, (hs.2.le.trans hs₀t).trans ht.2⟩
      refine le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      by_contra hgt
      exact (not_lt.mpr (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs₀t⟩, l, not_le.mp hgt⟩)) hu.2
  have hs₀_not : s₀ ∉ S := fun ⟨_, j, hj⟩ ↦ hj.not_ge (hle_s₀ j)
  have hs₀_lt_t : s₀ < t := lt_of_le_of_ne hs₀t fun h ↦ hs₀_not (h ▸ ⟨⟨ht.1, le_rfl⟩, j₀, hj₀⟩)
  choose s hs_mem hs_lt using fun k : ℕ ↦
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right s₀ (by positivity : (0 : ℝ) < 1 / (k + 1)))
  choose l hl_gt using fun k : ℕ ↦ (hs_mem k).2
  obtain ⟨j, hj_inf⟩ := Finite.exists_infinite_fiber l
  have hj_eq : φ j s₀ = B j := by
    refine le_antisymm (hle_s₀ j) ?_
    choose ψ hψ_eq hψ_gt using fun r : ℕ ↦ (Set.infinite_coe_iff.mp hj_inf).exists_gt r
    have hs_tend : Tendsto (fun r ↦ s (ψ r)) atTop (𝓝 s₀) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := s₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun r ↦ csInf_le hS_bdd (hs_mem (ψ r))) fun r ↦
          (hs_lt (ψ r)).le.trans (add_le_add le_rfl ((one_div_le_one_div
            (show (0 : ℝ) < (ψ r : ℝ) + 1 by positivity)
            (show (0 : ℝ) < (r : ℝ) + 1 by positivity)).mpr
              (by exact_mod_cast Nat.succ_le_succ (hψ_gt r).le)))
    exact ge_of_tendsto (((hcont j s₀ ⟨has₀, hs₀t.trans ht.2⟩).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs_tend, Eventually.of_forall fun r ↦
        ⟨(hs_mem (ψ r)).1.1, (hs_mem (ψ r)).1.2.trans ht.2⟩⟩))
      (Eventually.of_forall fun r ↦ (hψ_eq r ▸ hl_gt (ψ r)).le)
  obtain ⟨δ, hδ, hdrop_u⟩ := hdrop s₀ ⟨has₀, hs₀_lt_t.trans_le ht.2⟩ j hle_s₀ hj_eq
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hj_inf).exists_gt N
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    linarith [show (N : ℝ) ≤ k from Nat.cast_le.mpr hk_gt.le]
  exact (hdrop_u (s k) ⟨lt_of_le_of_ne (csInf_le hS_bdd (hs_mem k))
    fun h ↦ hs₀_not (h ▸ hs_mem k), by linarith [hs_lt k, hN_lt, h1]⟩).not_gt (hk_mem ▸ hl_gt k)
private lemma continuousOn_eval_ctrlSubsys_comp {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))}
    {S : Set ℝ} (hx : ContinuousOn x S) (j : Fin m) (p : MvPolynomial (Fin (n j)) ℝ) :
    ContinuousOn (fun s ↦ eval (ctrlSubsys j (x s) : Fin (n j) → ℝ) p) S :=
  (continuous_eval_ctrlSubsys p).comp_continuousOn hx
section
variable {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
  {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
  {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {ε : Fin m → ℕ → ℝ}
private lemma trap_sublevel_Icc (K : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (hε_anti : ∀ i : Fin m, StrictAnti (ε i))
    (hann : ∀ i : Fin m, ∀ x ∈ ctrlAnnularDomain V ε i 0,
      eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g K i) < 0)
    {x v : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))} {T : ℝ} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt x (v s) (Ici s) s)
    (hx_init : x 0 ∈ ctrlSublevelDomain V ε 0)
    (hx_ode : ∀ s ∈ Ico 0 T, ∀ j : Fin m, x s ∈ ctrlAnnularDomain V ε j 0 → ∀ r : Fin (n j),
      v s ⟨j, r⟩ = eval (ctrlSubsys j (x s) : Fin (n j) → ℝ) (f j r) +
        eval (x s : (Σ l, Fin (n l)) → ℝ) (g j r) +
        eval (ctrlSubsys j (x s) : Fin (n j) → ℝ) (K j r)) :
    ∀ t ∈ Icc 0 T, x t ∈ ctrlSublevelDomain V ε 0 := fun t ht i ↦ by
  refine barrier_le_of_neg_right_deriv_Icc
    (fun j ↦ continuousOn_eval_ctrlSubsys_comp hx_cont j (V j)) hx_init
    (fun s hs j hle hjeq ↦ ?_) t ht i
  have hann_mem : x s ∈ ctrlAnnularDomain V ε j 0 :=
    ⟨(hε_anti j Nat.zero_lt_one).le.trans hjeq.symm.le, hjeq.le, fun l _ ↦ hle l⟩
  simpa only [← hjeq] using neg_right_deriv_lt_eventually
    (hasDerivWithinAt_eval_ctrlSubsys (V := V) (hx_deriv s hs) j (hx_ode s hs j hann_mem))
    (hann j (x s) hann_mem)
private lemma stage_descent_step (Gk : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (hV_comp : ∀ i : Fin m,
      IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0})
    (hε_anti : ∀ i : Fin m, StrictAnti (ε i)) {k : ℕ}
    (hann : ∀ i : Fin m, ∀ x ∈ ctrlAnnularDomain V ε i k,
      eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g Gk i) < 0)
    {x v : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hx_cont : ContinuousOn x (Ici 0)) (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Ici t) t)
    (hx_ode : ∀ t ≥ 0, ∀ i : Fin m, x t ∈ ctrlAnnularDomain V ε i k → ∀ r : Fin (n i),
      v t ⟨i, r⟩ = eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (f i r) +
        eval (x t : (Σ l, Fin (n l)) → ℝ) (g i r) +
        eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (Gk i r))
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (htrap_k : ∀ t ≥ T₀, x t ∈ ctrlSublevelDomain V ε k) :
    ∃ T ≥ 0, ∀ t ≥ T, x t ∈ ctrlSublevelDomain V ε (k + 1) := by
  have hsub_j : ∀ j : Fin m, ∃ t_j ≥ T₀,
      ∀ t ≥ t_j, eval (ctrlSubsys j (x t) : Fin (n j) → ℝ) (V j) ≤ ε j (k + 1) := fun j ↦ by
    have hex_t : ∃ t_j ≥ T₀, eval (ctrlSubsys j (x t_j) : Fin (n j) → ℝ) (V j) ≤ ε j (k + 1) := by
      by_contra hnot; push Not at hnot
      have hall_ann : ∀ t ≥ T₀, x t ∈ ctrlAnnularDomain V ε j k := fun t ht ↦
        ⟨(hnot t ht).le, htrap_k t ht j, fun l _ ↦ htrap_k t ht l⟩
      let phi (z : EuclideanSpace ℝ (Σ l, Fin (n l))) :=
        eval (z : (Σ l, Fin (n l)) → ℝ) (ctrlLieDeriv V f g Gk j)
      obtain ⟨zmax, hzmax, hmax⟩ := ((isCompact_ctrlSublevelDomain hV_comp).of_isClosed_subset
        (isClosed_ctrlAnnularDomain V ε j k) fun z hz l ↦ (eq_or_ne l j).elim
          (fun h ↦ (h ▸ hz.2.1).trans ((hε_anti l).antitone (Nat.zero_le k)))
          fun h ↦ (hz.2.2 l h).trans ((hε_anti l).antitone (Nat.zero_le k))).exists_isMaxOn
        ⟨x T₀, hall_ann T₀ le_rfl⟩
        ((continuous_eval_poly _).comp (EuclideanSpace.equiv _ ℝ).continuous).continuousOn
      let t_big := T₀ +
        (eval (ctrlSubsys j (x T₀) : Fin (n j) → ℝ) (V j) - ε j (k + 1) + 1) / (-phi zmax)
      have hge : T₀ ≤ t_big := le_add_of_nonneg_right
        (div_nonneg (by linarith [hnot T₀ le_rfl]) (neg_pos.mpr (hann j zmax hzmax)).le)
      have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        ((continuousOn_eval_ctrlSubsys_comp (hx_cont.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hT₀))) j (V j)).sub (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ (hasDerivWithinAt_eval_ctrlSubsys (V := V) (hx_deriv s (hT₀.trans hs.1)) j
          (hx_ode s (hT₀.trans hs.1) j (hall_ann s hs.1))).sub
          (((hasDerivAt_id' s).const_mul (phi zmax)).congr_deriv (mul_one _)).hasDerivWithinAt)
        (fun s hs ↦ by
          simp only [zero_mul, neg_zero]; exact sub_nonpos.mpr (hmax (hall_ann s hs.1)))
        ⟨hge, le_rfl⟩
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq, zero_mul, neg_zero, Real.exp_zero,
        mul_one] at hgr
      linarith [hnot t_big hge, show phi zmax * (t_big - T₀) =
        -(eval (ctrlSubsys j (x T₀) : Fin (n j) → ℝ) (V j) - ε j (k + 1) + 1) by
          dsimp [t_big]
          rw [add_sub_cancel_left, div_neg, mul_neg, mul_div_cancel₀ _ (hann j zmax hzmax).ne]]
    obtain ⟨t_j, ht_j, hVj_le⟩ := hex_t
    refine ⟨t_j, ht_j, fun t ht ↦ barrier_le_of_neg_right_deriv_Icc (fun (_ : Fin 1) ↦
      continuousOn_eval_ctrlSubsys_comp (hx_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (hT₀.trans ht_j)))) j (V j)) (fun _ ↦ hVj_le)
      (fun s hs _ _ hjeq ↦ ?_) t ⟨ht, le_rfl⟩ 0⟩
    have hann_mem : x s ∈ ctrlAnnularDomain V ε j k :=
      ⟨hjeq.symm.le, htrap_k s (ht_j.trans hs.1) j, fun l _ ↦ htrap_k s (ht_j.trans hs.1) l⟩
    simpa only [← hjeq] using neg_right_deriv_lt_eventually (hasDerivWithinAt_eval_ctrlSubsys
      (V := V) (hx_deriv s (hT₀.trans (ht_j.trans hs.1))) j
      (hx_ode s (hT₀.trans (ht_j.trans hs.1)) j hann_mem)) (hann j (x s) hann_mem)
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, le_rfl, fun _ _ i ↦ i.elim0⟩
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm0)
    choose t_j ht_j_ge ht_j_le using hsub_j
    exact ⟨Finset.univ.sup' Finset.univ_nonempty t_j, hT₀.trans ((ht_j_ge ⟨0,
      Nat.pos_of_ne_zero hm0⟩).trans (Finset.le_sup' t_j (Finset.mem_univ _))), fun t ht j ↦
      ht_j_le j t ((Finset.le_sup' t_j (Finset.mem_univ j)).trans ht)⟩
private lemma tendsto_zero_of_nested_sublevels
    (hV_pos : ∀ i : Fin m, ∀ y : EuclideanSpace ℝ (Fin (n i)),
      eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0 → y ≠ 0 → 0 < eval (y : Fin (n i) → ℝ) (V i))
    (hV_comp : ∀ i : Fin m,
      IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0})
    (hε_anti : ∀ i : Fin m, StrictAnti (ε i)) (hε_zero : ∀ i : Fin m, Tendsto (ε i) atTop (𝓝 0))
    {x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))} (htrap0 : ∀ t ≥ 0, x t ∈ ctrlSublevelDomain V ε 0)
    (hstage : ∀ k : ℕ, ∃ T ≥ 0, ∀ t ≥ T, x t ∈ ctrlSublevelDomain V ε k) :
    Tendsto x atTop (𝓝 0) := by
  have hsub_tend : ∀ i : Fin m, Tendsto (fun t ↦ ctrlSubsys i (x t)) atTop (𝓝 0) := fun i ↦ by
    have hε_pos : ∀ k, 0 < ε i k := fun k ↦ (le_of_tendsto (hε_zero i) (eventually_atTop.mpr
      ⟨k + 1, fun n hn ↦ (hε_anti i).antitone hn⟩)).trans_lt (hε_anti i (Nat.lt_succ_self k))
    rw [Metric.tendsto_atTop]; intro δ hδ
    let A : Set (EuclideanSpace ℝ (Fin (n i))) :=
      {y | eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0} ∩ {y | δ ≤ ‖y‖}
    have hA_comp : IsCompact A :=
      (hV_comp i).inter_right (isClosed_le continuous_const continuous_norm)
    by_cases hA : A.Nonempty
    · have hV_cont : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin (n i)) ↦ eval (y : Fin (n i) → ℝ) (V i)) A :=
        ((continuous_eval_poly (V i)).comp
          (EuclideanSpace.equiv (Fin (n i)) ℝ).continuous).continuousOn
      obtain ⟨zmin, hzmin, hmin⟩ := hA_comp.exists_isMinOn hA hV_cont
      have hz_ne : zmin ≠ 0 := fun h0 ↦ by
        have hle : δ ≤ ‖zmin‖ := hzmin.2; rw [h0, norm_zero] at hle; linarith
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hε_zero i))
        (eval (zmin : Fin (n i) → ℝ) (V i)) (hV_pos i zmin hzmin.1 hz_ne)
      obtain ⟨T, hT, hT_le⟩ := hstage K; refine ⟨T, fun t ht ↦ ?_⟩; rw [dist_zero_right]
      by_contra hge; push Not at hge
      have h1 : eval (zmin : Fin (n i) → ℝ) (V i) ≤
          eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (V i) := hmin ⟨htrap0 t (hT.trans ht) i, hge⟩
      have h2 : ε i K < eval (zmin : Fin (n i) → ℝ) (V i) := by
        have h := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos K)] at h; exact h
      linarith [hT_le t ht i]
    · rw [Set.not_nonempty_iff_eq_empty] at hA; refine ⟨0, fun t ht ↦ ?_⟩; rw [dist_zero_right]
      by_contra hge; push Not at hge
      have ht_mem : ctrlSubsys i (x t) ∈ A := ⟨htrap0 t ht i, hge⟩; rw [hA] at ht_mem; exact ht_mem
  have hsum_tend : ∀ S : Finset (Fin m),
      Tendsto (fun t ↦ ∑ i ∈ S, ‖ctrlSubsys i (x t)‖ ^ 2) atTop (𝓝 0) := by classical
    intro S; induction S using Finset.induction with
    | empty => simp
    | insert a S ha ih =>
      have ha2 : Tendsto (fun t ↦ ‖ctrlSubsys a (x t)‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hsub_tend a).norm.pow 2
      simpa only [Finset.sum_insert ha, add_zero] using ha2.add ih
  have hnorm_sq : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 0) := by
    rw [show (fun t ↦ ‖x t‖ ^ 2) = fun t ↦ ∑ i : Fin m, ‖ctrlSubsys i (x t)‖ ^ 2 by
      ext t; rw [norm_sq_euclideanSpace_eq, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ (norm_sq_euclideanSpace_eq (ctrlSubsys i (x t))).symm]
    exact hsum_tend Finset.univ
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hnorm_sq (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨T, fun t ht ↦ ?_⟩; rw [dist_zero_right]
  have h1 := hT t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by simpa [Real.sq_sqrt hδ.le] using h1)
private lemma closedLoop_asymptotic_stability_of_schedule
    (G : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (hV_pos : ∀ i : Fin m, ∀ y : EuclideanSpace ℝ (Fin (n i)),
      eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0 → y ≠ 0 → 0 < eval (y : Fin (n i) → ℝ) (V i))
    (hV_comp : ∀ i : Fin m,
      IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0})
    (hε_anti : ∀ i : Fin m, StrictAnti (ε i)) (hε_zero : ∀ i : Fin m, Tendsto (ε i) atTop (𝓝 0))
    (hann : ∀ (i : Fin m) (k : ℕ), ∀ x ∈ ctrlAnnularDomain V ε i k,
      eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g (G k) i) < 0)
    {x v : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))} (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Ici t) t)
    (hx_init : x 0 ∈ ctrlSublevelDomain V ε 0)
    (hx_ode : ∀ t ≥ 0, ∀ (i : Fin m) (k : ℕ), x t ∈ ctrlAnnularDomain V ε i k → ∀ r : Fin (n i),
      v t ⟨i, r⟩ = eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (f i r) +
        eval (x t : (Σ j, Fin (n j)) → ℝ) (g i r) +
        eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (G k i r)) :
    (∀ t ≥ 0, x t ∈ ctrlSublevelDomain V ε 0) ∧
      (∀ k : ℕ, ∃ T ≥ 0, ∀ t ≥ T, x t ∈ ctrlSublevelDomain V ε k) ∧ Tendsto x atTop (𝓝 0) := by
  have htrap0 : ∀ t ≥ 0, x t ∈ ctrlSublevelDomain V ε 0 := fun t ht ↦
    trap_sublevel_Icc (G 0) hε_anti (fun i ↦ hann i 0) (hx_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hx_deriv s hs.1) hx_init (fun s hs j hj ↦ hx_ode s hs.1 j 0 hj) t ⟨ht, le_rfl⟩
  have hstage : ∀ k : ℕ, ∃ T ≥ 0, ∀ t ≥ T, x t ∈ ctrlSublevelDomain V ε k := fun k ↦ by
    induction k with
    | zero => exact ⟨0, le_rfl, htrap0⟩
    | succ k ih =>
      obtain ⟨T₀, hT₀, htrap_k⟩ := ih; exact stage_descent_step (G k) hV_comp hε_anti
        (fun i ↦ hann i k) hx_cont hx_deriv (fun t ht i hi ↦ hx_ode t ht i k hi) hT₀ htrap_k
  exact ⟨htrap0, hstage,
    tendsto_zero_of_nested_sublevels hV_pos hV_comp hε_anti hε_zero htrap0 hstage⟩
end

/-- **General nested-annular closed-loop asymptotic stability theorem**: trajectories with
right-hand derivative matching `effectiveFeedback` on each active annulus remain in
`ctrlSublevelDomain V ε 0`, enter every `ctrlSublevelDomain V ε k`, and converge to `0`. -/
theorem closedLoop_asymptotic_stability_of_annular_descent {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
    {ε : Fin m → ℕ → ℝ} (F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (hV_pos : ∀ i : Fin m, ∀ y : EuclideanSpace ℝ (Fin (n i)),
      eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0 → y ≠ 0 → 0 < eval (y : Fin (n i) → ℝ) (V i))
    (hV_comp : ∀ i : Fin m,
      IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval (y : Fin (n i) → ℝ) (V i) ≤ ε i 0})
    (hε_anti : ∀ i : Fin m, StrictAnti (ε i)) (hε_zero : ∀ i : Fin m, Tendsto (ε i) atTop (𝓝 0))
    (hann : ∀ (i : Fin m) (k : ℕ), ∀ x ∈ ctrlAnnularDomain V ε i k,
      eval (x : (Σ j, Fin (n j)) → ℝ)
        (ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i) < 0)
    {x v : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j))} (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Ici t) t)
    (hx_init : x 0 ∈ ctrlSublevelDomain V ε 0)
    (hx_ode : ∀ t ≥ 0, ∀ (i : Fin m) (k : ℕ), x t ∈ ctrlAnnularDomain V ε i k → ∀ r : Fin (n i),
      v t ⟨i, r⟩ = eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (f i r) +
        eval (x t : (Σ j, Fin (n j)) → ℝ) (g i r) +
        eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (effectiveFeedback V f g N ε F k i r)) :
    (∀ t ≥ 0, x t ∈ ctrlSublevelDomain V ε 0) ∧
      (∀ k : ℕ, ∃ T ≥ 0, ∀ t ≥ T, x t ∈ ctrlSublevelDomain V ε k) ∧ Tendsto x atTop (𝓝 0) :=
  closedLoop_asymptotic_stability_of_schedule (effectiveFeedback V f g N ε F) hV_pos
    hV_comp hε_anti hε_zero hann hx_cont hx_deriv hx_init hx_ode

/-- Every polynomial closed-loop vector field `closedLoopControlledField f g K` is locally
Lipschitz on all of `EuclideanSpace ℝ (Σ j, Fin (n j))`. -/
theorem locallyLipschitzOn_closedLoopControlledField
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (K : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ) :
    LocallyLipschitzOn Set.univ (closedLoopControlledField f g K) := by
  let σ := Σ j : Fin m, Fin (n j)
  let P : σ → MvPolynomial σ ℝ := fun v ↦
    ctrlEmbedSubsys v.1 (f v.1 v.2) + g v.1 v.2 + ctrlEmbedSubsys v.1 (K v.1 v.2)
  let e : EuclideanSpace ℝ σ ≃L[ℝ] (σ → ℝ) := EuclideanSpace.equiv σ ℝ
  let DF (y : EuclideanSpace ℝ σ) : EuclideanSpace ℝ σ →L[ℝ] EuclideanSpace ℝ σ :=
    e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun v ↦ ∑ w : σ,
      eval (e y) (pderiv w (P v)) • (ContinuousLinearMap.proj w : (σ → ℝ) →L[ℝ] ℝ)).comp
      e.toContinuousLinearMap)
  have hderiv : ∀ y, HasFDerivAt (closedLoopControlledField f g K) (DF y) y := fun y ↦ by
    have heval : closedLoopControlledField f g K = fun z ↦ e.symm (fun v ↦ eval (e z) (P v)) := by
      ext z v
      change eval (ctrlSubsys v.1 z : Fin (n v.1) → ℝ) (f v.1 v.2) + eval (z : σ → ℝ) (g v.1 v.2) +
        eval (ctrlSubsys v.1 z : Fin (n v.1) → ℝ) (K v.1 v.2) = eval (z : σ → ℝ) (P v)
      simp only [P, map_add, eval_ctrlEmbedSubsys]
    rw [heval]; exact (e.symm.hasFDerivAt (x := fun v ↦ eval (e y) (P v))).comp y
      ((TauCeti.hasFDerivAt_eval_family P (e y)).comp y e.hasFDerivAt)
  intro z _; have hbound_entry (v w : σ) : ∃ M : ℝ, ∀ y ∈ Metric.closedBall z 1,
      |eval (e y) (pderiv w (P v))| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn
      ((continuous_eval_poly (pderiv w (P v))).comp e.continuous).continuousOn
    exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩
  choose M hM using hbound_entry
  refine ⟨⟨Real.sqrt (∑ v : σ, (∑ w : σ, max (M v w) 0) ^ 2), Real.sqrt_nonneg _⟩,
    Metric.ball z 1, nhdsWithin_univ (a := z) ▸ Metric.ball_mem_nhds z zero_lt_one,
    (convex_ball z 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y _ ↦ (hderiv y).hasFDerivWithinAt) fun y hy ↦ ?_⟩
  change ‖DF y‖ ≤ _; refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), norm_sq_euclideanSpace_eq,
    Finset.sum_mul]; refine Finset.sum_le_sum fun v _ ↦ ?_
  have hDF_apply : DF y u v = ∑ w : σ, eval (e y) (pderiv w (P v)) * u w := by
    change ((ContinuousLinearMap.pi fun v ↦ ∑ w : σ,
      eval (e y) (pderiv w (P v)) • (ContinuousLinearMap.proj w : (σ → ℝ) →L[ℝ] ℝ)) (e u)) v = _
    simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; rfl
  have habs_le : |∑ w : σ, eval (e y) (pderiv w (P v)) * u w| ≤ (∑ w : σ, max (M v w) 0) * ‖u‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun w _ ↦ by
      rw [abs_mul]; exact mul_le_mul ((hM v w y (Metric.ball_subset_closedBall hy)).trans
        (le_max_left _ _)) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u w)
        (abs_nonneg _) (le_max_right _ _)).trans_eq (Finset.sum_mul _ _ _).symm
  rw [hDF_apply, ← mul_pow]; exact sq_le_sq' (abs_le.mp habs_le).1 (abs_le.mp habs_le).2

/-- **Global existence, uniqueness, and asymptotic stability for single-loop polynomial
feedback** on `{∀ i, V_i ≤ ε₀_i}`. -/
theorem existsUnique_globalODESol_closedLoopControlledField_tendsto_zero
    {V : ∀ i, MvPolynomial (Fin (n i)) ℝ} {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ}
    (K : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    {ε₀ : Fin m → ℝ} (hε₀_pos : ∀ i : Fin m, 0 < ε₀ i)
    (hV_pos : ∀ i : Fin m, ∀ y : EuclideanSpace ℝ (Fin (n i)),
      eval (y : Fin (n i) → ℝ) (V i) ≤ ε₀ i → y ≠ 0 → 0 < eval (y : Fin (n i) → ℝ) (V i))
    (hV_comp : ∀ i : Fin m,
      IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval (y : Fin (n i) → ℝ) (V i) ≤ ε₀ i})
    (hdesc : ∀ i : Fin m, ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      0 < eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) →
      eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) ≤ ε₀ i →
      (∀ j : Fin m, j ≠ i → eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε₀ j) →
      eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g K i) < 0)
    {x₀ : EuclideanSpace ℝ (Σ j, Fin (n j))}
    (hx₀ : ∀ i : Fin m, eval (ctrlSubsys i x₀ : Fin (n i) → ℝ) (V i) ≤ ε₀ i) :
    ∃ x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j)),
      ODE.IsGlobalForwardODESol (closedLoopControlledField f g K) Set.univ x₀ x ∧
      (∀ t ≥ 0, ∀ i : Fin m, eval (ctrlSubsys i (x t) : Fin (n i) → ℝ) (V i) ≤ ε₀ i) ∧
      Tendsto x atTop (𝓝 0) ∧ ∀ y : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j)),
        ODE.IsGlobalForwardODESol (closedLoopControlledField f g K) Set.univ x₀ y →
        EqOn y x (Ici 0) := by
  let ε : Fin m → ℕ → ℝ := fun i k ↦ ε₀ i / ((k : ℝ) + 1)
  have hε_anti : ∀ i : Fin m, StrictAnti (ε i) := fun i a b hab ↦
    div_lt_div_of_pos_left (hε₀_pos i) (by positivity) (by exact_mod_cast Nat.succ_lt_succ hab)
  have hε_zero : ∀ i : Fin m, Tendsto (ε i) atTop (𝓝 0) := fun i ↦ by
    simpa [ε, div_eq_mul_inv] using
      (tendsto_const_nhds (x := ε₀ i)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hann : ∀ (i : Fin m) (k : ℕ), ∀ x ∈ ctrlAnnularDomain V ε i k,
      eval (x : (Σ j, Fin (n j)) → ℝ) (ctrlLieDeriv V f g K i) < 0 := fun i k x hx ↦
    hdesc i x ((div_pos (hε₀_pos i) (by positivity)).trans_le hx.1)
      (hx.2.1.trans (by simpa [ε] using (hε_anti i).antitone (Nat.zero_le k)))
      fun j hji ↦ (hx.2.2 j hji).trans (by simpa [ε] using (hε_anti j).antitone (Nat.zero_le k))
  obtain ⟨x, hx_glob, hx_trap, hx_uniq⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
      (locallyLipschitzOn_closedLoopControlledField f g K)
      (isCompact_ctrlSublevelDomain fun i ↦ by simpa [ε] using hV_comp i) (Set.subset_univ _)
      (fun i ↦ by simpa [ε] using hx₀ i) fun T _ x hx ↦ trap_sublevel_Icc K hε_anti
        (fun i ↦ hann i 0) hx.continuousOn (fun _ hs ↦ hx.hasDerivWithinAt_Ici hs)
        (fun i ↦ by simpa [hx.apply_zero, ε] using hx₀ i)
        fun s _ j _ r ↦ closedLoopControlledField_apply f g K (x s) ⟨j, r⟩
  exact ⟨x, hx_glob, fun t ht i ↦ by simpa [ε] using hx_trap t ht i,
    (closedLoop_asymptotic_stability_of_schedule (V := V) (f := f) (g := g) (ε := ε) (fun _ ↦ K)
      (fun i y hy hne ↦ hV_pos i y (by simpa [ε] using hy) hne)
      (fun i ↦ by simpa [ε] using hV_comp i) hε_anti hε_zero hann hx_glob.continuousOn
      (fun t ht ↦ hx_glob.hasDerivWithinAt_Ici ht)
      (fun i ↦ by simpa [hx_glob.apply_zero, ε] using hx₀ i)
      fun t _ i _ _ r ↦ closedLoopControlledField_apply f g K (x t) ⟨i, r⟩).2.2, hx_uniq⟩

end ClosedLoopStability

/-! ### 5. Two-Subsystem Nonlinear Polynomial Witness -/

section Witness
/-- Subsystem state dimensions `(1, 1)` for the two-subsystem nonlinear witness. -/
abbrev witnessNDim : Fin 2 → ℕ := fun _ ↦ 1
/-- Coupled quadratic Lyapunov functions `V_0(x_0) = x_0^2`, `V_1(x_1) = x_1^2`. -/
noncomputable def witnessV : ∀ i : Fin 2, MvPolynomial (Fin (witnessNDim i)) ℝ := fun _ ↦ (X 0) ^ 2
/-- Local open-loop drifts: unstable `f_0(x_0) = x_0` and stable `f_1(x_1) = -2 x_1`. -/
noncomputable def witnessF : ∀ i : Fin 2, Fin (witnessNDim i) → MvPolynomial (Fin (witnessNDim i)) ℝ
  | 0, _ => X 0 | 1, _ => -2 * X 0
/-- Cubic interconnections `g_0 = (1/4) x_0 x_1^2`, `g_1 = (1/2) x_1 x_0^2`. -/
noncomputable def witnessG :
    ∀ i : Fin 2, Fin (witnessNDim i) → MvPolynomial (Σ j, Fin (witnessNDim j)) ℝ
  | 0, _ => C (1 / 4 : ℝ) * X ⟨0, 0⟩ * (X ⟨1, 0⟩) ^ 2
  | 1, _ => C (1 / 2 : ℝ) * X ⟨1, 0⟩ * (X ⟨0, 0⟩) ^ 2
/-- Neighborhood graph `N_0 = N_1 = {0, 1}` for the two-subsystem witness. -/
def witnessN : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
/-- Sublevel schedule `ε_i^k = 1 / (k + 1)` for the two-subsystem witness. -/
noncomputable def witnessEps : Fin 2 → ℕ → ℝ := fun _ k ↦ 1 / ((k : ℝ) + 1)
/-- Stabilizing decentralized feedback `u_0 = -3 x_0`, `u_1 = 0` for the witness. -/
noncomputable def witnessCtrl :
    ∀ i : Fin 2, Fin (witnessNDim i) → MvPolynomial (Fin (witnessNDim i)) ℝ
  | 0, _ => -3 * X 0 | 1, _ => 0
private lemma witnessEps_pos (i : Fin 2) (k : ℕ) : 0 < witnessEps i k :=
  div_pos one_pos (by positivity)
private lemma witnessEps_le_one (i : Fin 2) (k : ℕ) : witnessEps i k ≤ 1 :=
  div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
private lemma witness_pderiv_sq (r : Fin 1) :
    pderiv r (((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)) ^ 2) = 2 * X 0 := by
  rw [Subsingleton.elim r 0, pderiv_pow, pderiv_X, Pi.single_eq_same]; ring
private lemma witness_eval_uncontrolled0 (x : EuclideanSpace ℝ (Σ j, Fin (witnessNDim j))) :
    eval (x : (Σ j, Fin (witnessNDim j)) → ℝ)
      (uncontrolledLieDeriv witnessV witnessF witnessG 0) =
      (x ⟨0, 0⟩) ^ 2 * (2 + (1 / 2 : ℝ) * (x ⟨1, 0⟩) ^ 2) := by
  rw [uncontrolledLieDeriv_def, Fin.sum_univ_one]; simp only [witnessV, witnessF, witnessG,
    witness_pderiv_sq, map_mul, map_add, map_pow, map_ofNat, eval_C, eval_X,
    eval_ctrlEmbedSubsys, ctrlSubsys_apply]; ring
private lemma witness_eval_uncontrolled1 (x : EuclideanSpace ℝ (Σ j, Fin (witnessNDim j))) :
    eval (x : (Σ j, Fin (witnessNDim j)) → ℝ)
      (uncontrolledLieDeriv witnessV witnessF witnessG 1) =
      (x ⟨1, 0⟩) ^ 2 * (-4 + (x ⟨0, 0⟩) ^ 2) := by
  rw [uncontrolledLieDeriv_def, Fin.sum_univ_one]; simp only [witnessV, witnessF, witnessG,
    witness_pderiv_sq, map_mul, map_add, map_neg, map_pow, map_ofNat, eval_C, eval_X,
    eval_ctrlEmbedSubsys, ctrlSubsys_apply]; ring
private lemma witness_eval_ctrl0 (x : EuclideanSpace ℝ (Σ j, Fin (witnessNDim j))) :
    eval (x : (Σ j, Fin (witnessNDim j)) → ℝ)
      (ctrlLieDeriv witnessV witnessF witnessG witnessCtrl 0) =
      (x ⟨0, 0⟩) ^ 2 * (-4 + (1 / 2 : ℝ) * (x ⟨1, 0⟩) ^ 2) := by
  rw [ctrlLieDeriv_def, Fin.sum_univ_one]; simp only [witnessV, witnessF, witnessG, witnessCtrl,
    witness_pderiv_sq, map_mul, map_add, map_neg, map_pow, map_ofNat, eval_C, eval_X,
    eval_ctrlEmbedSubsys, ctrlSubsys_apply]; ring
/-- Subsystem `0` lies in `controlActivationSet` at every step `k`. -/
theorem witness_zero_mem_controlActivationSet (k : ℕ) :
    0 ∈ controlActivationSet witnessV witnessF witnessG witnessN witnessEps k := by
  let x : EuclideanSpace ℝ (Σ j, Fin (witnessNDim j)) := WithLp.toLp 2
    fun v ↦ match v.1 with | 0 => Real.sqrt (witnessEps 0 k) | 1 => 0
  refine ⟨x, by rw [witness_eval_uncontrolled0]; positivity,
    by simpa [witnessV, ctrlSubsys_apply] using Real.sq_sqrt (witnessEps_pos 0 k).le,
    fun j _ hji ↦ ?_⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · exact absurd rfl hji
  · simpa [witnessV, x] using (witnessEps_pos 1 k).le
/-- Subsystem `1` never requires control (`1 ∉ controlActivationSet`) at any step `k`. -/
theorem witness_one_notMem_controlActivationSet (k : ℕ) :
    1 ∉ controlActivationSet witnessV witnessF witnessG witnessN witnessEps k := by
  refine notMem_controlActivationSet_of_strict_descent fun x hx1 hx0 ↦ ?_
  rw [witness_eval_uncontrolled1]
  nlinarith [witnessEps_pos 1 k, witnessEps_le_one 0 k, show (x ⟨1, 0⟩) ^ 2 = witnessEps 1 k by
    simpa [witnessV] using hx1, show (x ⟨0, 0⟩) ^ 2 ≤ witnessEps 0 k by
    simpa [witnessV] using hx0 0 (Finset.mem_univ _) (by decide)]
/-- Strict control feasibility for subsystem `0` at every step `k`. -/
theorem witness_isControlStrictFeasible_zero (k : ℕ) :
    IsControlStrictFeasible witnessV witnessF witnessG witnessN witnessEps k 0
      (witnessCtrl 0) := by
  refine ⟨fun r ↦ by simp [witnessCtrl], fun x hx0 hx1 ↦ ?_⟩
  rw [show ctrlLieDeriv witnessV witnessF witnessG (singleSubsysFeedback 0 (witnessCtrl 0)) 0 =
    ctrlLieDeriv witnessV witnessF witnessG witnessCtrl 0 by simp [ctrlLieDeriv_def],
    witness_eval_ctrl0]
  nlinarith [witnessEps_pos 0 k, witnessEps_le_one 1 k, show (x ⟨0, 0⟩) ^ 2 = witnessEps 0 k by
    simpa [witnessV] using hx0, show (x ⟨1, 0⟩) ^ 2 ≤ witnessEps 1 k by
    simpa [witnessV] using hx1 1 (Finset.mem_univ _) (by decide)]
private lemma witness_control_sos_zero_witness (k : ℕ) :
    ∃ (σ : Fin 2 → MvPolynomial (CtrlNeighborVar witnessNDim witnessN 0) ℝ)
      (s₀ : MvPolynomial (CtrlNeighborVar witnessNDim witnessN 0) ℝ),
      IsSumSq s₀ ∧ (∀ j, IsSumSq (σ j)) ∧ neighborEmbed witnessN 0 s₀ =
        -ctrlLieDeriv witnessV witnessF witnessG (singleSubsysFeedback 0 (witnessCtrl 0)) 0 -
          neighborEmbed witnessN 0 (σ 1) *
            (C (witnessEps 1 k) - ctrlEmbedSubsys 1 (witnessV 1)) := by
  have heps1 := witnessEps_le_one 1 k
  let nx0 : MvPolynomial (CtrlNeighborVar witnessNDim witnessN 0) ℝ :=
    X ⟨⟨0, Finset.mem_univ 0⟩, 0⟩
  let c₀ := C (Real.sqrt (4 - (1 / 2 : ℝ) * witnessEps 1 k)) * nx0
  let c₁ := C (Real.sqrt (1 / 2 : ℝ)) * nx0
  refine ⟨fun j ↦ if j = 1 then c₁ ^ 2 else 0, c₀ ^ 2, (IsSquare.sq c₀).isSumSq,
    fun j ↦ by dsimp only; split_ifs <;> [exact (IsSquare.sq c₁).isSumSq; exact IsSumSq.zero], ?_⟩
  simp only [c₀, c₁, nx0, ↓reduceIte, map_pow, mul_pow, map_mul, neighborEmbed_def,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, rename_X, ctrlLieDeriv_def,
    singleSubsysFeedback_self, Fin.sum_univ_one, witnessV, witnessF, witnessG, witnessCtrl,
    witness_pderiv_sq, ctrlEmbedSubsys_def, map_neg, map_ofNat]
  rw [← map_pow, Real.sq_sqrt (by linarith), ← map_pow, Real.sq_sqrt (by norm_num), map_sub,
    map_mul, map_ofNat, show (C (1 / 2 : ℝ) : MvPolynomial (Σ j, Fin (witnessNDim j)) ℝ) =
      2 * C (1 / 4 : ℝ) by rw [← map_ofNat C 2, ← map_mul]; norm_num]; ring
/-- Explicit neighborhood polynomial SOS certificate for subsystem `0` at every step `k`. -/
theorem witness_isControlSOSFeasible_zero (k : ℕ) :
    IsControlSOSFeasible witnessV witnessF witnessG witnessN witnessEps k 0 (witnessCtrl 0) := by
  obtain ⟨σ, s₀, hs₀, hσ, heq⟩ := witness_control_sos_zero_witness k
  exact ⟨0, σ, s₀, hs₀, fun j _ ↦ hσ j,
    by simpa [show (witnessN 0).erase 0 = {1} by decide] using heq⟩
/-- Explicit uncontrolled Step-3 SOS certificate for subsystem `1` at every step `k`. -/
theorem witness_isUncontrolledStepSOSFeasible_one (k : ℕ) :
    IsUncontrolledStepSOSFeasible witnessV witnessF witnessG witnessN witnessEps k 1 := by
  have heps0 := witnessEps_le_one 0 k
  let nx1 : MvPolynomial (CtrlNeighborVar witnessNDim witnessN 1) ℝ :=
    X ⟨⟨1, Finset.mem_univ 1⟩, 0⟩
  let c₀ := C (Real.sqrt (4 - witnessEps 0 k)) * nx1
  refine ⟨0, fun j ↦ if j = 0 then nx1 ^ 2 else 0, c₀ ^ 2, IsSumSq.zero, (IsSquare.sq c₀).isSumSq,
    fun j _ ↦ by
      dsimp only; split_ifs <;> [exact (IsSquare.sq nx1).isSumSq; exact IsSumSq.zero], ?_⟩
  have h21 : (C (1 / 2 : ℝ) : MvPolynomial (Σ j, Fin (witnessNDim j)) ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  rw [witnessN, Fin.sum_univ_two]; simp only [c₀, nx1, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    map_pow, mul_pow, map_mul, map_zero, zero_mul, sub_zero, neighborEmbed_def,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, rename_X, uncontrolledLieDeriv_def,
    Fin.sum_univ_one, witnessV, witnessF, witnessG, witness_pderiv_sq, ctrlEmbedSubsys_def,
    map_neg, map_ofNat]; rw [← map_pow, Real.sq_sqrt (by linarith), map_sub, map_ofNat]
  linear_combination X ⟨1, 0⟩ ^ 2 * X ⟨0, 0⟩ ^ 2 * h21
private theorem witness_effectiveFeedback_eq (k : ℕ) (j : Fin 2) :
    effectiveFeedback witnessV witnessF witnessG witnessN witnessEps (fun _ ↦ witnessCtrl) k j =
      witnessCtrl j := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [effectiveFeedback, ite_eq_left (witness_zero_mem_controlActivationSet k)]
  · rw [effectiveFeedback, ite_eq_right (witness_one_notMem_controlActivationSet k)]; rfl
/-- Every stage of the two-subsystem nonlinear witness satisfies `IsControlledStepSOSFeasible`. -/
theorem witness_isControlledStepSOSFeasible (k : ℕ) (i : Fin 2) : IsControlledStepSOSFeasible
    witnessV witnessF witnessG witnessN witnessEps k (fun _ ↦ witnessCtrl) i := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · obtain ⟨σ, s₀, hs₀, hσ, heq⟩ := witness_control_sos_zero_witness k
    refine ⟨0, fun j ↦ if j = 1 then σ 1 else 0, s₀, IsSumSq.zero, hs₀, fun j _ ↦ by
      dsimp only; split_ifs <;> [exact hσ 1; exact IsSumSq.zero], ?_⟩
    rw [show ctrlLieDeriv witnessV witnessF witnessG (effectiveFeedback witnessV witnessF witnessG
      witnessN witnessEps (fun _ ↦ witnessCtrl) k) 0 = ctrlLieDeriv witnessV witnessF witnessG
      (singleSubsysFeedback 0 (witnessCtrl 0)) 0 by simp [ctrlLieDeriv_def,
        witness_effectiveFeedback_eq], witnessN, Fin.sum_univ_two]
    simpa [Fin.isValue, Fin.reduceEq] using heq
  · obtain ⟨σ₀, σ, s₀, hσ₀, hs₀, hσ, heq⟩ := witness_isUncontrolledStepSOSFeasible_one k
    exact ⟨σ₀, σ, s₀, hσ₀, hs₀, hσ, by rwa [show ctrlLieDeriv witnessV witnessF witnessG
      (effectiveFeedback witnessV witnessF witnessG witnessN witnessEps (fun _ ↦ witnessCtrl) k) 1 =
      uncontrolledLieDeriv witnessV witnessF witnessG 1 by simp [ctrlLieDeriv_def,
        uncontrolledLieDeriv_def, witness_effectiveFeedback_eq, witnessCtrl]]⟩
/-- **Global existence, uniqueness, and asymptotic stability of the two-subsystem nonlinear
closed-loop witness** on `{x | x_0^2 ≤ 1 ∧ x_1^2 ≤ 1}`. -/
theorem witness_existsUnique_globalODESol_tendsto_zero
    {x₀ : EuclideanSpace ℝ (Σ j, Fin (witnessNDim j))}
    (hx₀ : ∀ i : Fin 2, eval (ctrlSubsys i x₀ : Fin (witnessNDim i) → ℝ) (witnessV i) ≤ 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Σ j, Fin (witnessNDim j)),
      ODE.IsGlobalForwardODESol (closedLoopControlledField witnessF witnessG witnessCtrl)
        Set.univ x₀ x ∧ (∀ t ≥ 0, ∀ i : Fin 2,
          eval (ctrlSubsys i (x t) : Fin (witnessNDim i) → ℝ) (witnessV i) ≤ 1) ∧
      Tendsto x atTop (𝓝 0) ∧ ∀ y : ℝ → EuclideanSpace ℝ (Σ j, Fin (witnessNDim j)),
        ODE.IsGlobalForwardODESol (closedLoopControlledField witnessF witnessG witnessCtrl)
          Set.univ x₀ y → EqOn y x (Ici 0) :=
  existsUnique_globalODESol_closedLoopControlledField_tendsto_zero (V := witnessV) (f := witnessF)
    (g := witnessG) witnessCtrl (fun _ ↦ zero_lt_one) (fun i y _ hne ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp only [witnessV, map_pow, eval_X] <;>
        exact sq_pos_of_ne_zero fun h0 ↦ hne (by ext r; fin_cases r; exact h0))
    (fun i ↦ IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_le
      ((continuous_eval_poly (witnessV i)).comp (EuclideanSpace.equiv _ ℝ).continuous)
      continuous_const) fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact Real.sqrt_one ▸ Real.le_sqrt_of_sq_le (show ‖y‖ ^ 2 ≤ 1 by
          rw [norm_sq_euclideanSpace_eq]
          fin_cases i <;> simpa [Fin.sum_univ_one, witnessV] using hy))
    (fun i x hpos _ hj ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · rw [witness_eval_ctrl0]; nlinarith [show (x ⟨1, 0⟩) ^ 2 ≤ 1 by
          simpa [witnessV] using hj 1 (by decide), show 0 < (x ⟨0, 0⟩) ^ 2 by
          simpa [witnessV] using hpos]
      · rw [show ctrlLieDeriv witnessV witnessF witnessG witnessCtrl 1 = uncontrolledLieDeriv
          witnessV witnessF witnessG 1 by simp [ctrlLieDeriv_def, uncontrolledLieDeriv_def,
          witnessCtrl], witness_eval_uncontrolled1]
        nlinarith [show (x ⟨0, 0⟩) ^ 2 ≤ 1 by simpa [witnessV] using hj 0 (by decide),
          show 0 < (x ⟨1, 0⟩) ^ 2 by simpa [witnessV] using hpos]) hx₀
end Witness
end Papers.arxiv_1501_05266
