module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Pavel Pudlák, Neil Thapen,
   "The Space Complexity of Cutting Planes Refutations", lipics-ccc-2015-433, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.433. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_433.Prerequisites.Logic.ProofComplexity.CuttingPlanesCalculus
public import PaperLib.Logic.ProofTheory.Resolution.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Size

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blackboard Cutting Planes Space Model and Preliminaries

Core definitions and basic lemmas for Section 2 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*:

* Boolean axioms (`boolAxiomPos`, `boolAxiomNeg`, `IsBoolAxiom`), positive integer linear
  combinations (`IsPosLinComb`), Chvátal–Gomory division (`IsCutRule`), and blackboard steps
  (`IsCPStep`).
* Blackboard Cutting Planes derivations and refutations (`CPSpaceDeriv`), with inequality space,
  variable instance space, variable space without repetitions, total binary space, coefficient
  bounds ($\mathrm{CP}^k$), and distinct-coefficient bounds.
* Translation of propositional clauses and CNFs to linear inequalities (`clauseToCP`, `cnfToCP`),
  and the complete tree contradiction $\mathrm{CT}_n$ (`ctClause`, `ctCNF`, `ctIneq`, `ctCP`).
* Modular trace combinator `CPTrace` with composition (`trans`), monotonicity (`mono`), and
  assumption-register framing (`frameWithAxioms`), together with Lemma 2.1 (in-place operations
  with 1 free register and adding positive linear combinations of axioms with 2 free registers).
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 1. Boolean Axioms and Cutting Planes Inference Rules -/

section Rules

variable {σ : Type*}

/-- Positive Boolean axiom $x \ge 0$. -/
noncomputable def boolAxiomPos (x : σ) : LinIneq σ :=
  ⟨Finsupp.single x 1, 0⟩

/-- Negative Boolean axiom $-x \ge -1$ (equivalently $1 - x \ge 0$). -/
noncomputable def boolAxiomNeg (x : σ) : LinIneq σ :=
  ⟨Finsupp.single x (-1), -1⟩

/-- Predicate for Boolean axioms ($x \ge 0$ or $-x \ge -1$). -/
def IsBoolAxiom (I : LinIneq σ) : Prop :=
  (∃ x : σ, I = boolAxiomPos x) ∨ (∃ x : σ, I = boolAxiomNeg x)

@[simp] theorem coeff_boolAxiomPos (x : σ) :
    (boolAxiomPos x).coeff = Finsupp.single x 1 := by rfl

@[simp] theorem rhs_boolAxiomPos (x : σ) :
    (boolAxiomPos x).rhs = 0 := by rfl

@[simp] theorem coeff_boolAxiomNeg (x : σ) :
    (boolAxiomNeg x).coeff = Finsupp.single x (-1) := by rfl

@[simp] theorem rhs_boolAxiomNeg (x : σ) :
    (boolAxiomNeg x).rhs = -1 := by rfl

theorem eval_boolAxiomPos (a : σ → Bool) (x : σ) :
    (boolAxiomPos x).eval a := by
  rw [LinIneq.eval_def, coeff_boolAxiomPos, rhs_boolAxiomPos]
  rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]
  cases a x <;> simp

theorem eval_boolAxiomNeg (a : σ → Bool) (x : σ) :
    (boolAxiomNeg x).eval a := by
  rw [LinIneq.eval_def, coeff_boolAxiomNeg, rhs_boolAxiomNeg]
  rw [Finsupp.support_single _ (by decide : (-1 : ℤ) ≠ 0), Finset.sum_singleton,
    Finsupp.single_eq_same]
  cases a x <;> simp

theorem IsBoolAxiom.eval {I : LinIneq σ} (hI : IsBoolAxiom I) (a : σ → Bool) :
    I.eval a := by
  rcases hI with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact eval_boolAxiomPos a x
  · exact eval_boolAxiomNeg a x

/-- `J` follows from configuration `M` by the positive integer linear combination rule
(taking any nonempty finite collection of premises from `M` with strictly positive integer
multipliers). -/
def IsPosLinComb (M : Finset (LinIneq σ)) (J : LinIneq σ) : Prop :=
  ∃ (S : Finset (LinIneq σ)) (s : LinIneq σ → ℕ),
    S ⊆ M ∧ S.Nonempty ∧ (∀ I ∈ S, 0 < s I) ∧
    J.coeff = ∑ I ∈ S, (s I : ℤ) • I.coeff ∧
    J.rhs = ∑ I ∈ S, (s I : ℤ) * I.rhs

/-- `J` follows from configuration `M` by the Chvátal–Gomory cut (division-and-rounding) rule. -/
def IsCutRule (M : Finset (LinIneq σ)) (J : LinIneq σ) : Prop :=
  ∃ I ∈ M, ∃ s : ℤ, 0 < s ∧ (∀ x : σ, s ∣ I.coeff x) ∧ J = I.divCeil s

/-- `J` is derivable in one inference step from configuration `M` (a Boolean axiom, a positive
linear combination of inequalities in `M`, or a cut rule applied to an inequality in `M`). -/
def IsCPInference (M : Finset (LinIneq σ)) (J : LinIneq σ) : Prop :=
  IsBoolAxiom J ∨ IsPosLinComb M J ∨ IsCutRule M J

/-- Helper predicate asserting `M'` equals `M ∪ {J}` without requiring `DecidableEq`. -/
def IsInsertConfig (M M' : Finset (LinIneq σ)) (J : LinIneq σ) : Prop :=
  ∀ I : LinIneq σ, I ∈ M' ↔ I = J ∨ I ∈ M

/-- One valid blackboard transition $M \to M'$ from axiom set `F`:
axiom download, inference (including Boolean axioms), or erasure ($M' \subseteq M$). -/
def IsCPStep (F : Finset (LinIneq σ)) (M M' : Finset (LinIneq σ)) : Prop :=
  (∃ J ∈ F, IsInsertConfig M M' J) ∨
  (∃ J : LinIneq σ, IsCPInference M J ∧ IsInsertConfig M M' J) ∨
  M' ⊆ M

theorem isBoolAxiom_iff (I : LinIneq σ) :
    IsBoolAxiom I ↔ (∃ x : σ, I = boolAxiomPos x) ∨ (∃ x : σ, I = boolAxiomNeg x) := Iff.rfl

theorem isBoolAxiom_boolAxiomPos (x : σ) : IsBoolAxiom (boolAxiomPos x) :=
  Or.inl ⟨x, rfl⟩

theorem isBoolAxiom_boolAxiomNeg (x : σ) : IsBoolAxiom (boolAxiomNeg x) :=
  Or.inr ⟨x, rfl⟩

theorem isPosLinComb_iff (M : Finset (LinIneq σ)) (J : LinIneq σ) :
    IsPosLinComb M J ↔
      ∃ (S : Finset (LinIneq σ)) (s : LinIneq σ → ℕ),
        S ⊆ M ∧ S.Nonempty ∧ (∀ I ∈ S, 0 < s I) ∧
        J.coeff = ∑ I ∈ S, (s I : ℤ) • I.coeff ∧
        J.rhs = ∑ I ∈ S, (s I : ℤ) * I.rhs := Iff.rfl

theorem isCutRule_iff (M : Finset (LinIneq σ)) (J : LinIneq σ) :
    IsCutRule M J ↔
      ∃ I ∈ M, ∃ s : ℤ, 0 < s ∧ (∀ x : σ, s ∣ I.coeff x) ∧ J = I.divCeil s := Iff.rfl

theorem IsCutRule.of_divCeil {M : Finset (LinIneq σ)} {I : LinIneq σ}
    (hI : I ∈ M) {s : ℤ} (hs : 0 < s) (hdiv : ∀ x : σ, s ∣ I.coeff x) :
    IsCutRule M (I.divCeil s) :=
  ⟨I, hI, s, hs, hdiv, rfl⟩

theorem isCPInference_iff (M : Finset (LinIneq σ)) (J : LinIneq σ) :
    IsCPInference M J ↔ IsBoolAxiom J ∨ IsPosLinComb M J ∨ IsCutRule M J := Iff.rfl

theorem IsCPInference.of_boolAxiom {M : Finset (LinIneq σ)} {J : LinIneq σ}
    (h : IsBoolAxiom J) : IsCPInference M J := Or.inl h

theorem IsCPInference.of_posLinComb {M : Finset (LinIneq σ)} {J : LinIneq σ}
    (h : IsPosLinComb M J) : IsCPInference M J := Or.inr (Or.inl h)

theorem IsCPInference.of_cutRule {M : Finset (LinIneq σ)} {J : LinIneq σ}
    (h : IsCutRule M J) : IsCPInference M J := Or.inr (Or.inr h)

theorem isInsertConfig_iff (M M' : Finset (LinIneq σ)) (J : LinIneq σ) :
    IsInsertConfig M M' J ↔ ∀ I : LinIneq σ, I ∈ M' ↔ I = J ∨ I ∈ M := Iff.rfl

theorem isInsertConfig_insert (M : Finset (LinIneq σ)) (J : LinIneq σ) [DecidableEq (LinIneq σ)] :
    IsInsertConfig M (insert J M) J :=
  fun _ ↦ Finset.mem_insert

theorem isCPStep_iff (F M M' : Finset (LinIneq σ)) :
    IsCPStep F M M' ↔
      (∃ J ∈ F, IsInsertConfig M M' J) ∨
      (∃ J : LinIneq σ, IsCPInference M J ∧ IsInsertConfig M M' J) ∨
      M' ⊆ M := Iff.rfl

theorem IsCPStep.of_axiom {F M M' : Finset (LinIneq σ)} {J : LinIneq σ}
    (hJ : J ∈ F) (hins : IsInsertConfig M M' J) : IsCPStep F M M' :=
  Or.inl ⟨J, hJ, hins⟩

theorem IsCPStep.of_inference {F M M' : Finset (LinIneq σ)} {J : LinIneq σ}
    (hinf : IsCPInference M J) (hins : IsInsertConfig M M' J) : IsCPStep F M M' :=
  Or.inr (Or.inl ⟨J, hinf, hins⟩)

theorem IsCPStep.of_subset {F M M' : Finset (LinIneq σ)} (hsub : M' ⊆ M) :
    IsCPStep F M M' :=
  Or.inr (Or.inr hsub)

theorem IsPosLinComb.mono {M M' : Finset (LinIneq σ)} {J : LinIneq σ}
    (hMM' : M ⊆ M') (h : IsPosLinComb M J) : IsPosLinComb M' J := by
  rcases h with ⟨S, s, hSM, hne, hpos, hcoeff, hrhs⟩
  exact ⟨S, s, hSM.trans hMM', hne, hpos, hcoeff, hrhs⟩

theorem IsCutRule.mono {M M' : Finset (LinIneq σ)} {J : LinIneq σ}
    (hMM' : M ⊆ M') (h : IsCutRule M J) : IsCutRule M' J := by
  rcases h with ⟨I, hIM, s, hs, hdiv, hJ⟩
  exact ⟨I, hMM' hIM, s, hs, hdiv, hJ⟩

theorem IsCPInference.mono {M M' : Finset (LinIneq σ)} {J : LinIneq σ}
    (hMM' : M ⊆ M') (h : IsCPInference M J) : IsCPInference M' J := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.mono hMM'))
  · exact Or.inr (Or.inr (h.mono hMM'))

theorem IsPosLinComb.smul {M : Finset (LinIneq σ)} {I : LinIneq σ}
    (hI : I ∈ M) {s : ℕ} (hs : 0 < s) : IsPosLinComb M ((s : ℤ) • I) := by
  refine ⟨{I}, fun _ ↦ s, Finset.singleton_subset_iff.mpr hI, Finset.singleton_nonempty I,
    fun _ _ ↦ hs, ?_, ?_⟩
  · simp
  · simp

theorem IsPosLinComb.add_smul {M : Finset (LinIneq σ)} {I₁ I₂ : LinIneq σ}
    (h₁ : I₁ ∈ M) (h₂ : I₂ ∈ M) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    IsPosLinComb M ((s₁ : ℤ) • I₁ + (s₂ : ℤ) • I₂) := by
  classical
  by_cases heq : I₁ = I₂
  · subst heq
    refine ⟨{I₁}, fun _ ↦ s₁ + s₂, Finset.singleton_subset_iff.mpr h₁,
      Finset.singleton_nonempty I₁, fun _ _ ↦ Nat.add_pos_left hs₁ s₂, ?_, ?_⟩
    · simp only [LinIneq.coeff_add, LinIneq.coeff_smul, Finset.sum_singleton, Nat.cast_add]
      rw [← _root_.add_smul]
    · simp only [LinIneq.rhs_add, LinIneq.rhs_smul, Finset.sum_singleton, Nat.cast_add]; ring
  · refine ⟨{I₁, I₂}, fun J ↦ if J = I₁ then s₁ else s₂, ?_, ⟨I₁, by simp⟩, ?_, ?_, ?_⟩
    · intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl <;> assumption
    · intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl
      · simpa using hs₁
      · simpa [Ne.symm heq] using hs₂
    · rw [Finset.sum_pair heq]
      simp [Ne.symm heq]
    · rw [Finset.sum_pair heq]
      simp [Ne.symm heq]

theorem IsPosLinComb.add {M : Finset (LinIneq σ)} {I₁ I₂ : LinIneq σ}
    (h₁ : I₁ ∈ M) (h₂ : I₂ ∈ M) : IsPosLinComb M (I₁ + I₂) := by
  have h := IsPosLinComb.add_smul h₁ h₂ (s₁ := 1) (s₂ := 1) Nat.one_pos Nat.one_pos
  have heq : ((1 : ℕ) : ℤ) • I₁ + ((1 : ℕ) : ℤ) • I₂ = I₁ + I₂ := by
    ext x <;> simp
  rwa [heq] at h

private lemma eval_sum_smul (a : σ → Bool) (S : Finset (LinIneq σ)) (s : LinIneq σ → ℕ)
    (hS : ∀ I ∈ S, I.eval a) :
    (LinIneq.mk (∑ I ∈ S, (s I : ℤ) • I.coeff) (∑ I ∈ S, (s I : ℤ) * I.rhs)).eval a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [LinIneq.eval_def]
    simp only [Finset.sum_empty, Finsupp.support_zero, ge_iff_le, le_refl]
  | insert I S hIS ih =>
    rw [Finset.sum_insert hIS, Finset.sum_insert hIS]
    have h1 : ((s I : ℤ) • I).eval a :=
      LinIneq.eval_smul (Int.natCast_nonneg _) (hS I (Finset.mem_insert_self I S))
    have h2 : (LinIneq.mk (∑ J ∈ S, (s J : ℤ) • J.coeff) (∑ J ∈ S, (s J : ℤ) * J.rhs)).eval a :=
      ih fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ)
    have hadd := LinIneq.eval_add h1 h2
    rw [LinIneq.add_def, LinIneq.smul_def] at hadd
    exact hadd

theorem IsPosLinComb.eval {M : Finset (LinIneq σ)} {J : LinIneq σ}
    (h : IsPosLinComb M J) {a : σ → Bool} (hM : ∀ I ∈ M, I.eval a) : J.eval a := by
  rcases h with ⟨S, s, hSM, _, _, hcoeff, hrhs⟩
  have hmk : J = ⟨∑ I ∈ S, (s I : ℤ) • I.coeff, ∑ I ∈ S, (s I : ℤ) * I.rhs⟩ := by
    ext x
    · exact congrFun (congrArg DFunLike.coe hcoeff) x
    · exact hrhs
  rw [hmk]
  exact eval_sum_smul a S s fun I hI ↦ hM I (hSM hI)

theorem IsCutRule.eval {M : Finset (LinIneq σ)} {J : LinIneq σ}
    (h : IsCutRule M J) {a : σ → Bool} (hM : ∀ I ∈ M, I.eval a) : J.eval a := by
  rcases h with ⟨I, hIM, s, hs, hdiv, rfl⟩
  exact LinIneq.eval_divCeil hs hdiv (hM I hIM)

theorem IsCPInference.eval {M : Finset (LinIneq σ)} {J : LinIneq σ}
    (h : IsCPInference M J) {a : σ → Bool} (hM : ∀ I ∈ M, I.eval a) : J.eval a := by
  rcases h with h | h | h
  · exact h.eval a
  · exact h.eval hM
  · exact h.eval hM

theorem IsCPStep.eval {F M M' : Finset (LinIneq σ)}
    (hstep : IsCPStep F M M') {a : σ → Bool}
    (hF : ∀ I ∈ F, I.eval a) (hM : ∀ I ∈ M, I.eval a) :
    ∀ I ∈ M', I.eval a := by
  intro I hI
  rcases hstep with ⟨J, hJF, hins⟩ | ⟨J, hinf, hins⟩ | hsub
  · rcases (hins I).mp hI with rfl | hIM
    · exact hF I hJF
    · exact hM I hIM
  · rcases (hins I).mp hI with rfl | hIM
    · exact hinf.eval hM
    · exact hM I hIM
  · exact hM I (hsub hI)

end Rules

/-! ### 2. Blackboard Cutting Planes Derivations and Space Measures -/

section SpaceDeriv

variable {σ : Type*}

/-- A blackboard Cutting Planes derivation from axiom set `F`: a nonempty sequence of memory
configurations starting at `∅` and advancing by valid `IsCPStep` transitions. -/
@[ext]
structure CPSpaceDeriv (F : Finset (LinIneq σ)) where
  /-- Sequence of blackboard memory configurations $M_0, M_1, \dots, M_\ell$. -/
  configs : List (Finset (LinIneq σ))
  /-- The sequence of configurations is nonempty. -/
  nonempty : configs ≠ []
  /-- The initial blackboard configuration $M_0$ is empty. -/
  start_empty : configs.head nonempty = ∅
  /-- Every consecutive pair $(M_i, M_{i+1})$ is a valid Cutting Planes blackboard step. -/
  step_valid : ∀ (i : ℕ) (hi : i + 1 < configs.length),
    IsCPStep F configs[i] configs[i + 1]

/-- Number of steps $\ell$ in a blackboard derivation $M_0, \dots, M_\ell$. -/
def CPSpaceDeriv.size {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) : ℕ :=
  π.configs.length - 1

/-- `π` derives inequality `I` if `I` lies in its final memory configuration $M_\ell$. -/
def CPSpaceDeriv.Proves {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) (I : LinIneq σ) : Prop :=
  I ∈ π.configs.getLast π.nonempty

/-- `π` is a Cutting Planes refutation of `F` if it derives $0 \ge 1$. -/
def CPSpaceDeriv.IsRefutation {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) : Prop :=
  π.Proves LinIneq.zeroLeOne

/-- Binary length of an integer ignoring its sign (at least 1 bit). -/
def intBitLength (z : ℤ) : ℕ :=
  max 1 z.natAbs.size

/-- Inequality space of a configuration $M$: the number of inequalities in $M$. -/
def ineqSpaceConfig (M : Finset (LinIneq σ)) : ℕ :=
  M.card

/-- Variable instance space of a configuration $M$: sum of the number of nonzero-coefficient
variables over all inequalities in $M$. -/
def varInstanceSpaceConfig (M : Finset (LinIneq σ)) : ℕ :=
  ∑ I ∈ M, I.coeff.support.card

/-- Variable space without repetitions of a configuration $M$: number of distinct variables
appearing with nonzero coefficient in at least one inequality of $M$. -/
def varSetSpaceConfig [DecidableEq σ] (M : Finset (LinIneq σ)) : ℕ :=
  (M.biUnion fun I ↦ I.coeff.support).card

/-- Total binary symbol length of a single inequality: sum of binary lengths of all nonzero
coefficients and the constant term. -/
def ineqTotalSpace (I : LinIneq σ) : ℕ :=
  (∑ x ∈ I.coeff.support, intBitLength (I.coeff x)) + intBitLength I.rhs

/-- Total space of a configuration $M$: sum of `ineqTotalSpace` over $I \in M$. -/
def totalSpaceConfig (M : Finset (LinIneq σ)) : ℕ :=
  ∑ I ∈ M, ineqTotalSpace I

/-- Inequality space of a Cutting Planes derivation $\Pi$: maximum of $|M_i|$. -/
def CPSpaceDeriv.ineqSpace {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) : ℕ :=
  (π.configs.map ineqSpaceConfig).foldr max 0

/-- Variable instance space of a Cutting Planes derivation $\Pi$. -/
def CPSpaceDeriv.varInstanceSpace {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) : ℕ :=
  (π.configs.map varInstanceSpaceConfig).foldr max 0

/-- Variable space without repetitions of a Cutting Planes derivation $\Pi$. -/
def CPSpaceDeriv.varSetSpace [DecidableEq σ] {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) : ℕ :=
  (π.configs.map varSetSpaceConfig).foldr max 0

/-- Total binary space of a Cutting Planes derivation $\Pi$. -/
def CPSpaceDeriv.totalSpace {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) : ℕ :=
  (π.configs.map totalSpaceConfig).foldr max 0

/-- Every variable coefficient of inequality `I` has absolute value at most `k`. -/
def CoeffBounded (k : ℕ) (I : LinIneq σ) : Prop :=
  ∀ x : σ, (I.coeff x).natAbs ≤ k

/-- A Cutting Planes derivation is a $\mathrm{CP}^k$ derivation if every inequality appearing in
every configuration has all variable coefficients bounded in absolute value by `k`. -/
def CPSpaceDeriv.CoeffBounded (k : ℕ) {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) : Prop :=
  ∀ M ∈ π.configs, ∀ I ∈ M, Papers.lipics_ccc_2015_433.CoeffBounded k I

/-- Number of distinct integer coefficients (including `0` if present) appearing across all
variables of `σ` in inequality `I`. -/
def distinctCoeffCount [Fintype σ] (I : LinIneq σ) : ℕ :=
  (Finset.univ.image I.coeff).card

/-- Every inequality in every configuration of `π` uses at most `b` distinct coefficients. -/
def CPSpaceDeriv.DistinctCoeffBounded [Fintype σ] (b : ℕ) {F : Finset (LinIneq σ)}
    (π : CPSpaceDeriv F) : Prop :=
  ∀ M ∈ π.configs, ∀ I ∈ M, distinctCoeffCount I ≤ b

/-- Minimum inequality space needed to refute `F` in Cutting Planes. -/
noncomputable def minIneqSpace (F : Finset (LinIneq σ)) : ℕ :=
  sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.ineqSpace ≤ s }

/-- Minimum variable instance space needed to refute `F` in Cutting Planes. -/
noncomputable def minVarInstanceSpace (F : Finset (LinIneq σ)) : ℕ :=
  sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.varInstanceSpace ≤ s }

/-- Minimum variable space without repetitions needed to refute `F` in Cutting Planes. -/
noncomputable def minVarSetSpace [DecidableEq σ] (F : Finset (LinIneq σ)) : ℕ :=
  sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.varSetSpace ≤ s }

/-- Minimum inequality space needed to refute `F` in $\mathrm{CP}^k$. -/
noncomputable def minCoeffBoundedIneqSpace (k : ℕ) (F : Finset (LinIneq σ)) : ℕ :=
  sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.CoeffBounded k ∧ π.ineqSpace ≤ s }

theorem CPSpaceDeriv.size_eq {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) :
    π.size = π.configs.length - 1 := by rfl

theorem CPSpaceDeriv.proves_iff {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) (I : LinIneq σ) :
    π.Proves I ↔ I ∈ π.configs.getLast π.nonempty := Iff.rfl

theorem CPSpaceDeriv.isRefutation_iff {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) :
    π.IsRefutation ↔ LinIneq.zeroLeOne ∈ π.configs.getLast π.nonempty := Iff.rfl

theorem intBitLength_eq (z : ℤ) : intBitLength z = max 1 z.natAbs.size := by rfl

theorem ineqSpaceConfig_eq (M : Finset (LinIneq σ)) : ineqSpaceConfig M = M.card := by rfl

theorem varInstanceSpaceConfig_eq (M : Finset (LinIneq σ)) :
    varInstanceSpaceConfig M = ∑ I ∈ M, I.coeff.support.card := by rfl

theorem varSetSpaceConfig_eq [DecidableEq σ] (M : Finset (LinIneq σ)) :
    varSetSpaceConfig M = (M.biUnion fun I ↦ I.coeff.support).card := by rfl

theorem ineqTotalSpace_eq (I : LinIneq σ) :
    ineqTotalSpace I = (∑ x ∈ I.coeff.support, intBitLength (I.coeff x)) + intBitLength I.rhs := by
  rfl

theorem totalSpaceConfig_eq (M : Finset (LinIneq σ)) :
    totalSpaceConfig M = ∑ I ∈ M, ineqTotalSpace I := by rfl

theorem coeffBounded_iff (k : ℕ) (I : LinIneq σ) :
    CoeffBounded k I ↔ ∀ x : σ, (I.coeff x).natAbs ≤ k := Iff.rfl

theorem CoeffBounded.mono {k₁ k₂ : ℕ} {I : LinIneq σ} (h : k₁ ≤ k₂) (hI : CoeffBounded k₁ I) :
    CoeffBounded k₂ I :=
  fun x ↦ (hI x).trans h

theorem CoeffBounded.zeroLeOne (k : ℕ) : CoeffBounded k (LinIneq.zeroLeOne : LinIneq σ) := by
  intro x
  rw [LinIneq.coeff_zeroLeOne]
  simp

theorem CoeffBounded.boolAxiomPos {k : ℕ} (hk : 1 ≤ k) (x : σ) :
    CoeffBounded k (boolAxiomPos x) := by
  intro y
  rw [coeff_boolAxiomPos]
  by_cases h : x = y
  · subst h; simp [hk]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; simp

theorem CoeffBounded.boolAxiomNeg {k : ℕ} (hk : 1 ≤ k) (x : σ) :
    CoeffBounded k (boolAxiomNeg x) := by
  intro y
  rw [coeff_boolAxiomNeg]
  by_cases h : x = y
  · subst h; simp [hk]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; simp

theorem CPSpaceDeriv.coeffBounded_iff (k : ℕ) {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) :
    π.CoeffBounded k ↔
      ∀ M ∈ π.configs, ∀ I ∈ M, Papers.lipics_ccc_2015_433.CoeffBounded k I := Iff.rfl

theorem distinctCoeffCount_eq [Fintype σ] (I : LinIneq σ) :
    distinctCoeffCount I = (Finset.univ.image I.coeff).card := by rfl

theorem CPSpaceDeriv.distinctCoeffBounded_iff [Fintype σ] (b : ℕ) {F : Finset (LinIneq σ)}
    (π : CPSpaceDeriv F) :
    π.DistinctCoeffBounded b ↔ ∀ M ∈ π.configs, ∀ I ∈ M, distinctCoeffCount I ≤ b := Iff.rfl

theorem minIneqSpace_eq_sInf (F : Finset (LinIneq σ)) :
    minIneqSpace F = sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.ineqSpace ≤ s } := by
  rfl

theorem minVarInstanceSpace_eq_sInf (F : Finset (LinIneq σ)) :
    minVarInstanceSpace F =
      sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.varInstanceSpace ≤ s } := by rfl

theorem minVarSetSpace_eq_sInf [DecidableEq σ] (F : Finset (LinIneq σ)) :
    minVarSetSpace F =
      sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.varSetSpace ≤ s } := by rfl

theorem minCoeffBoundedIneqSpace_eq_sInf (k : ℕ) (F : Finset (LinIneq σ)) :
    minCoeffBoundedIneqSpace k F =
      sInf { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.CoeffBounded k ∧ π.ineqSpace ≤ s } :=
  by rfl

theorem le_minVarSetSpace [DecidableEq σ] {F : Finset (LinIneq σ)} {w : ℕ}
    (hne : ∃ π : CPSpaceDeriv F, π.IsRefutation)
    (hle : ∀ π : CPSpaceDeriv F, π.IsRefutation → w ≤ π.varSetSpace) :
    w ≤ minVarSetSpace F := by
  rcases hne with ⟨π₀, hπ₀⟩
  rw [minVarSetSpace_eq_sInf]
  have hS : { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.varSetSpace ≤ s }.Nonempty :=
    ⟨π₀.varSetSpace, π₀, hπ₀, le_rfl⟩
  apply le_csInf hS
  rintro s ⟨π, hπ, hs⟩
  exact (hle π hπ).trans hs

theorem le_minVarInstanceSpace {F : Finset (LinIneq σ)} {w : ℕ}
    (hne : ∃ π : CPSpaceDeriv F, π.IsRefutation)
    (hle : ∀ π : CPSpaceDeriv F, π.IsRefutation → w ≤ π.varInstanceSpace) :
    w ≤ minVarInstanceSpace F := by
  rcases hne with ⟨π₀, hπ₀⟩
  rw [minVarInstanceSpace_eq_sInf]
  have hS : { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.varInstanceSpace ≤ s }.Nonempty :=
    ⟨π₀.varInstanceSpace, π₀, hπ₀, le_rfl⟩
  apply le_csInf hS
  rintro s ⟨π, hπ, hs⟩
  exact (hle π hπ).trans hs

private lemma foldr_max_le_iff {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ) :
    (l.map f).foldr max 0 ≤ b ↔ ∀ x ∈ l, f x ≤ b := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem CPSpaceDeriv.ineqSpace_le_iff {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) (s : ℕ) :
    π.ineqSpace ≤ s ↔ ∀ M ∈ π.configs, M.card ≤ s :=
  foldr_max_le_iff π.configs ineqSpaceConfig s

theorem CPSpaceDeriv.varInstanceSpace_le_iff {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F)
    (s : ℕ) : π.varInstanceSpace ≤ s ↔ ∀ M ∈ π.configs, varInstanceSpaceConfig M ≤ s :=
  foldr_max_le_iff π.configs varInstanceSpaceConfig s

theorem CPSpaceDeriv.varSetSpace_le_iff [DecidableEq σ] {F : Finset (LinIneq σ)}
    (π : CPSpaceDeriv F) (s : ℕ) :
    π.varSetSpace ≤ s ↔ ∀ M ∈ π.configs, varSetSpaceConfig M ≤ s :=
  foldr_max_le_iff π.configs varSetSpaceConfig s

theorem CPSpaceDeriv.totalSpace_le_iff {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F) (s : ℕ) :
    π.totalSpace ≤ s ↔ ∀ M ∈ π.configs, totalSpaceConfig M ≤ s :=
  foldr_max_le_iff π.configs totalSpaceConfig s

theorem varSetSpaceConfig_le_varInstanceSpaceConfig [DecidableEq σ] (M : Finset (LinIneq σ)) :
    varSetSpaceConfig M ≤ varInstanceSpaceConfig M :=
  Finset.card_biUnion_le

theorem CPSpaceDeriv.varSetSpace_le_varInstanceSpace [DecidableEq σ] {F : Finset (LinIneq σ)}
    (π : CPSpaceDeriv F) : π.varSetSpace ≤ π.varInstanceSpace := by
  rw [π.varSetSpace_le_iff]
  intro M hM
  exact (varSetSpaceConfig_le_varInstanceSpaceConfig M).trans
    ((π.varInstanceSpace_le_iff π.varInstanceSpace).mp le_rfl M hM)

theorem CPSpaceDeriv.varInstanceSpace_le_mul_ineqSpace [Fintype σ] {F : Finset (LinIneq σ)}
    (π : CPSpaceDeriv F) : π.varInstanceSpace ≤ Fintype.card σ * π.ineqSpace := by
  rw [π.varInstanceSpace_le_iff]
  intro M hM
  calc varInstanceSpaceConfig M
      = ∑ I ∈ M, I.coeff.support.card := rfl
    _ ≤ ∑ _I ∈ M, Fintype.card σ := Finset.sum_le_sum fun I _ ↦ Finset.card_le_univ _
    _ = M.card * Fintype.card σ := by simp
    _ = Fintype.card σ * M.card := mul_comm _ _
    _ ≤ Fintype.card σ * π.ineqSpace :=
        Nat.mul_le_mul_left _ ((π.ineqSpace_le_iff π.ineqSpace).mp le_rfl M hM)

theorem minVarSetSpace_le_minVarInstanceSpace [DecidableEq σ] {F : Finset (LinIneq σ)}
    (h : ∃ π : CPSpaceDeriv F, π.IsRefutation) :
    minVarSetSpace F ≤ minVarInstanceSpace F := by
  rcases h with ⟨π₀, hπ₀⟩
  have hne : { s : ℕ | ∃ π : CPSpaceDeriv F, π.IsRefutation ∧ π.varInstanceSpace ≤ s }.Nonempty :=
    ⟨π₀.varInstanceSpace, π₀, hπ₀, le_rfl⟩
  apply le_csInf hne
  rintro s ⟨π, hπ, hs⟩
  exact Nat.sInf_le ⟨π, hπ, π.varSetSpace_le_varInstanceSpace.trans hs⟩

theorem minVarInstanceSpace_le {F : Finset (LinIneq σ)} {π : CPSpaceDeriv F}
    (hπ : π.IsRefutation) : minVarInstanceSpace F ≤ π.varInstanceSpace :=
  Nat.sInf_le ⟨π, hπ, le_rfl⟩

theorem minIneqSpace_le {F : Finset (LinIneq σ)} {π : CPSpaceDeriv F}
    (hπ : π.IsRefutation) : minIneqSpace F ≤ π.ineqSpace :=
  Nat.sInf_le ⟨π, hπ, le_rfl⟩

theorem CPSpaceDeriv.sound {F : Finset (LinIneq σ)} (π : CPSpaceDeriv F)
    {a : σ → Bool} (hF : ∀ I ∈ F, I.eval a) :
    ∀ M ∈ π.configs, ∀ I ∈ M, I.eval a := by
  have hidx : ∀ (i : ℕ) (hi : i < π.configs.length), ∀ I ∈ π.configs[i], I.eval a := by
    intro i
    induction i with
    | zero =>
      intro hi I hI
      have h0 : π.configs[0] = ∅ := by
        simpa [List.head_eq_getElem] using π.start_empty
      rw [h0] at hI
      exact absurd hI (Finset.notMem_empty I)
    | succ i ih =>
      intro hi
      exact (π.step_valid i hi).eval hF (ih (Nat.lt_of_succ_lt hi))
  intro M hM
  rcases List.mem_iff_getElem.mp hM with ⟨i, hi, rfl⟩
  exact hidx i hi

theorem CPSpaceDeriv.IsRefutation.unsatisfiable {F : Finset (LinIneq σ)}
    {π : CPSpaceDeriv F} (href : π.IsRefutation) :
    ProofComplexity.CuttingPlanes.IsUnsatisfiable F := by
  rw [ProofComplexity.CuttingPlanes.isUnsatisfiable_iff,
    ProofComplexity.CuttingPlanes.isSatisfiable_iff]
  rintro ⟨a, ha⟩
  have hlast : π.configs.getLast π.nonempty ∈ π.configs := List.getLast_mem π.nonempty
  exact LinIneq.not_eval_zeroLeOne a (π.sound ha _ hlast _ href)

theorem intBitLength_le_of_natAbs_le {z : ℤ} {B : ℕ} (hB : 1 ≤ B) (hz : z.natAbs ≤ B) :
    intBitLength z ≤ B.size := by
  unfold intBitLength
  have h1 : 1 ≤ B.size := Nat.size_pos.mpr (by omega)
  exact max_le h1 (Nat.size_le_size hz)

theorem distinctCoeffCount_le_of_coeffBounded [Fintype σ] {k : ℕ} {I : LinIneq σ}
    (h : CoeffBounded k I) : distinctCoeffCount I ≤ 2 * k + 1 := by
  unfold distinctCoeffCount
  have hsub : Finset.univ.image I.coeff ⊆ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    rw [Finset.mem_Icc]
    have hx := h x
    omega
  calc (Finset.univ.image I.coeff).card
      ≤ (Finset.Icc (-(k : ℤ)) (k : ℤ)).card := Finset.card_le_card hsub
    _ = 2 * k + 1 := by
        rw [Int.card_Icc]
        omega

end SpaceDeriv

/-! ### 3. CNF Translation and the Complete Tree Contradiction $\mathrm{CT}_n$ -/

section CNFAndCT

variable {σ : Type*}

/-- Translation of a propositional clause `C` into a Cutting Planes linear inequality:
$\sum_{x \in P} x + \sum_{x \in N} (1 - x) \ge 1$. -/
noncomputable def clauseToCP [DecidableEq σ] (C : Clause σ) : LinIneq σ :=
  clauseToLinIneq
    ((C.filter fun l ↦ l.polarity = true).image Literal.var)
    ((C.filter fun l ↦ l.polarity = false).image Literal.var)

/-- Translation of a propositional CNF formula `F` into a set of Cutting Planes inequalities. -/
noncomputable def cnfToCP [DecidableEq σ] (F : CNFFormula σ) : Finset (LinIneq σ) := by
  classical exact F.image clauseToCP

theorem clauseToCP_eq [DecidableEq σ] (C : Clause σ) :
    clauseToCP C = clauseToLinIneq
      ((C.filter fun l ↦ l.polarity = true).image Literal.var)
      ((C.filter fun l ↦ l.polarity = false).image Literal.var) := by rfl

theorem mem_cnfToCP_iff [DecidableEq σ] (F : CNFFormula σ) (I : LinIneq σ) :
    I ∈ cnfToCP F ↔ ∃ C ∈ F, clauseToCP C = I := by
  classical
  simp [cnfToCP]

theorem clauseToCP_mem_cnfToCP [DecidableEq σ] {F : CNFFormula σ} {C : Clause σ} (hC : C ∈ F) :
    clauseToCP C ∈ cnfToCP F :=
  (mem_cnfToCP_iff F (clauseToCP C)).mpr ⟨C, hC, rfl⟩

theorem eval_clauseToCP [DecidableEq σ] (a : σ → Bool) (C : Clause σ) :
    (clauseToCP C).eval a ↔ evalClause C a = true := by
  unfold clauseToCP
  rw [eval_clauseToLinIneq, evalClause_eq_true_iff]
  constructor
  · rintro (⟨x, hx, hax⟩ | ⟨x, hx, hax⟩)
    · rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
      rw [Finset.mem_filter] at hl
      exact ⟨l, hl.1, by rw [Literal.eval_eq_true_iff, hl.2, hax]⟩
    · rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
      rw [Finset.mem_filter] at hl
      exact ⟨l, hl.1, by rw [Literal.eval_eq_true_iff, hl.2, hax]⟩
  · rintro ⟨l, hlC, hleval⟩
    rw [Literal.eval_eq_true_iff] at hleval
    cases hp : l.polarity
    · right
      refine ⟨l.var, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlC, hp⟩, rfl⟩, ?_⟩
      simpa [hp] using hleval
    · left
      refine ⟨l.var, Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlC, hp⟩, rfl⟩, ?_⟩
      simpa [hp] using hleval

theorem isUnsatisfiable_cnfToCP_iff [DecidableEq σ] (F : CNFFormula σ) :
    ProofComplexity.CuttingPlanes.IsUnsatisfiable (cnfToCP F) ↔
      ¬ PropositionalResolution.IsSatisfiable F := by
  classical
  rw [ProofComplexity.CuttingPlanes.isUnsatisfiable_iff,
    ProofComplexity.CuttingPlanes.isSatisfiable_iff,
    PropositionalResolution.isSatisfiable_iff]
  apply not_congr
  refine exists_congr fun a ↦ ?_
  rw [PropositionalResolution.satisfies_iff]
  constructor
  · intro h C hC
    exact (eval_clauseToCP a C).mp (h (clauseToCP C) (Finset.mem_image_of_mem clauseToCP hC))
  · intro h I hI
    rcases Finset.mem_image.mp hI with ⟨C, hCF, rfl⟩
    exact (eval_clauseToCP a C).mpr (h C hCF)

/-- The clause of $\mathrm{CT}_n$ falsified uniquely by assignment `α`:
$\bigvee_{\alpha(i)=0} x_i \vee \bigvee_{\alpha(i)=1} \neg x_i$. -/
def ctClause (n : ℕ) (α : Fin n → Bool) : Clause (Fin n) :=
  Finset.univ.image fun i ↦ ⟨i, !α i⟩

/-- The complete tree contradiction $\mathrm{CT}_n$ as a CNF formula on `Fin n`. -/
def ctCNF (n : ℕ) : CNFFormula (Fin n) :=
  Finset.univ.image (ctClause n)

/-- The Cutting Planes inequality corresponding to `ctClause n α`. -/
noncomputable def ctIneq (n : ℕ) (α : Fin n → Bool) : LinIneq (Fin n) :=
  clauseToCP (ctClause n α)

/-- The complete tree contradiction $\mathrm{CT}_n$ as a set of Cutting Planes inequalities. -/
noncomputable def ctCP (n : ℕ) : Finset (LinIneq (Fin n)) :=
  cnfToCP (ctCNF n)

theorem mem_ctClause_iff (n : ℕ) (α : Fin n → Bool) (l : Literal (Fin n)) :
    l ∈ ctClause n α ↔ ∃ i : Fin n, (⟨i, !α i⟩ : Literal (Fin n)) = l := by
  simp [ctClause]

theorem mem_ctCNF_iff (n : ℕ) (C : Clause (Fin n)) :
    C ∈ ctCNF n ↔ ∃ α : Fin n → Bool, ctClause n α = C := by
  simp [ctCNF]

theorem ctClause_mem_ctCNF (n : ℕ) (α : Fin n → Bool) :
    ctClause n α ∈ ctCNF n :=
  (mem_ctCNF_iff n (ctClause n α)).mpr ⟨α, rfl⟩

theorem ctIneq_eq (n : ℕ) (α : Fin n → Bool) :
    ctIneq n α = clauseToCP (ctClause n α) := by rfl

theorem eval_ctClause_iff (n : ℕ) (α β : Fin n → Bool) :
    evalClause (ctClause n α) β = true ↔ β ≠ α := by
  rw [evalClause_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hval⟩ hEq
    subst hEq
    rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
    rw [Literal.eval_eq_true_iff] at hval
    cases h : β i <;> simp [h] at hval
  · intro hne
    have hex : ∃ i : Fin n, β i ≠ α i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    refine ⟨⟨i, !α i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    rw [Literal.eval_eq_true_iff]
    cases hb : β i <;> cases ha : α i <;> simp_all

theorem eval_ctIneq_iff (n : ℕ) (α β : Fin n → Bool) :
    (ctIneq n α).eval β ↔ β ≠ α := by
  rw [ctIneq, eval_clauseToCP, eval_ctClause_iff]

theorem ctIneq_mem_ctCP (n : ℕ) (α : Fin n → Bool) :
    ctIneq n α ∈ ctCP n := by
  classical
  exact Finset.mem_image_of_mem clauseToCP
    (Finset.mem_image_of_mem (ctClause n) (Finset.mem_univ α))

theorem mem_ctCP_iff (n : ℕ) (I : LinIneq (Fin n)) :
    I ∈ ctCP n ↔ ∃ α : Fin n → Bool, I = ctIneq n α := by
  classical
  simp only [ctCP, cnfToCP, ctCNF, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, ⟨α, rfl⟩, rfl⟩
    exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩
    exact ⟨ctClause n α, ⟨α, rfl⟩, rfl⟩

theorem ctCNF_unsatisfiable (n : ℕ) : ¬ PropositionalResolution.IsSatisfiable (ctCNF n) := by
  rw [PropositionalResolution.isSatisfiable_iff]
  rintro ⟨α, hα⟩
  rw [PropositionalResolution.satisfies_iff] at hα
  have h := hα (ctClause n α) (Finset.mem_image_of_mem _ (Finset.mem_univ α))
  exact (eval_ctClause_iff n α α).mp h rfl

theorem ctCP_unsatisfiable (n : ℕ) :
    ProofComplexity.CuttingPlanes.IsUnsatisfiable (ctCP n) :=
  (isUnsatisfiable_cnfToCP_iff (ctCNF n)).mpr (ctCNF_unsatisfiable n)

theorem card_ctCNF (n : ℕ) : (ctCNF n).card = 2 ^ n := by
  have hinj : Function.Injective (ctClause n) := by
    intro α β hEq
    funext i
    have hmem : (⟨i, !α i⟩ : Literal (Fin n)) ∈ ctClause n β := by
      rw [← hEq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    injection hj with hvar hpol
    subst j
    cases h1 : α i <;> cases h2 : β i <;> simp_all
  rw [ctCNF, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private lemma finset_sum_single_apply {α : Type*} [DecidableEq α] (s : Finset α) (c : ℤ) (i : α) :
    (∑ x ∈ s, Finsupp.single x c) i = if i ∈ s then c else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi, Ne.symm hi]

theorem ctIneq_coeff (n : ℕ) (α : Fin n → Bool) (i : Fin n) :
    (ctIneq n α).coeff i = if α i then -1 else 1 := by
  classical
  have hpos : (ctClause n α |>.filter fun l ↦ l.polarity = true).image Literal.var =
      Finset.univ.filter fun j : Fin n ↦ α j = false := by
    ext j
    simp only [ctClause, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨⟨k, rfl⟩, hpol⟩, rfl⟩
      simpa using hpol
    · intro hj
      exact ⟨⟨j, true⟩, ⟨⟨j, by simp [hj]⟩, rfl⟩, rfl⟩
  have hneg : (ctClause n α |>.filter fun l ↦ l.polarity = false).image Literal.var =
      Finset.univ.filter fun j : Fin n ↦ α j = true := by
    ext j
    simp only [ctClause, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨⟨k, rfl⟩, hpol⟩, rfl⟩
      simpa using hpol
    · intro hj
      exact ⟨⟨j, false⟩, ⟨⟨j, by simp [hj]⟩, rfl⟩, rfl⟩
  unfold ctIneq clauseToCP
  rw [hpos, hneg, clauseToLinIneq_def]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [finset_sum_single_apply, finset_sum_single_apply]
  cases ha : α i <;> simp [ha]

theorem ctIneq_rhs (n : ℕ) (α : Fin n → Bool) :
    (ctIneq n α).rhs = 1 - ((Finset.univ.filter fun j : Fin n ↦ α j = true).card : ℤ) := by
  classical
  have hneg : (ctClause n α |>.filter fun l ↦ l.polarity = false).image Literal.var =
      Finset.univ.filter fun j : Fin n ↦ α j = true := by
    ext j
    simp only [ctClause, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨⟨k, rfl⟩, hpol⟩, rfl⟩
      simpa using hpol
    · intro hj
      exact ⟨⟨j, false⟩, ⟨⟨j, by simp [hj]⟩, rfl⟩, rfl⟩
  unfold ctIneq clauseToCP
  rw [hneg, clauseToLinIneq_def]

end CNFAndCT

/-! ### 4. Composable Blackboard Traces and Lemma 2.1 -/

section TracesAndLemma21

variable {σ : Type*}

/-- A valid sequence of Cutting Planes blackboard steps from configuration `M₁` to `M₂`
such that every configuration along the trace satisfies invariant `P`. -/
structure CPTrace (F : Finset (LinIneq σ)) (P : Finset (LinIneq σ) → Prop)
    (M₁ M₂ : Finset (LinIneq σ)) where
  /-- Sequence of blackboard configurations from `M₁` to `M₂`. -/
  configs : List (Finset (LinIneq σ))
  /-- Nonempty trace. -/
  nonempty : configs ≠ []
  /-- Starts at `M₁`. -/
  head_eq : configs.head nonempty = M₁
  /-- Ends at `M₂`. -/
  last_eq : configs.getLast nonempty = M₂
  /-- Invariant `P` holds at every configuration. -/
  inv : ∀ M ∈ configs, P M
  /-- Every consecutive pair is a valid CP step from `F`. -/
  step_valid : ∀ (i : ℕ) (hi : i + 1 < configs.length),
    IsCPStep F configs[i] configs[i + 1]

/-- Number of transitions in a trace. -/
def CPTrace.size {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M₁ M₂ : Finset (LinIneq σ)} (t : CPTrace F P M₁ M₂) : ℕ :=
  t.configs.length - 1

/-- Zero-step reflexive trace. -/
def CPTrace.refl {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M : Finset (LinIneq σ)} (hM : P M) : CPTrace F P M M where
  configs := [M]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  inv := by intro X hX; simp only [List.mem_singleton] at hX; subst hX; exact hM
  step_valid := by intro i hi; simp at hi

/-- Single-step trace. -/
def CPTrace.single {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M₁ M₂ : Finset (LinIneq σ)} (hstep : IsCPStep F M₁ M₂) (h₁ : P M₁) (h₂ : P M₂) :
    CPTrace F P M₁ M₂ where
  configs := [M₁, M₂]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  inv := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl <;> assumption
  step_valid := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact hstep

theorem CPTrace.size_refl {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M : Finset (LinIneq σ)} (hM : P M) : (CPTrace.refl (F := F) hM).size = 0 := by rfl

theorem CPTrace.size_single {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M₁ M₂ : Finset (LinIneq σ)} (hstep : IsCPStep F M₁ M₂) (h₁ : P M₁) (h₂ : P M₂) :
    (CPTrace.single hstep h₁ h₂).size = 1 := by rfl

/-- Sequential composition of two traces `M₁ ⇝ M₂` and `M₂ ⇝ M₃`. -/
def CPTrace.trans {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M₁ M₂ M₃ : Finset (LinIneq σ)}
    (t₁ : CPTrace F P M₁ M₂) (t₂ : CPTrace F P M₂ M₃) : CPTrace F P M₁ M₃ where
  configs := t₁.configs ++ t₂.configs.tail
  nonempty := List.append_ne_nil_of_left_ne_nil t₁.nonempty _
  head_eq := by
    rw [List.head_append_of_ne_nil t₁.nonempty]
    exact t₁.head_eq
  last_eq := by
    cases ht₂ : t₂.configs with
    | nil => exact absurd ht₂ t₂.nonempty
    | cons a l =>
      cases l with
      | nil =>
        have hM₂ : M₂ = M₃ := by
          have h1 := t₂.head_eq
          have h2 := t₂.last_eq
          simp only [ht₂, List.head_cons] at h1
          simp only [ht₂, List.getLast_singleton] at h2
          exact h1.symm.trans h2
        simp only [List.tail_cons, List.append_nil]
        exact t₁.last_eq.trans hM₂
      | cons b l' =>
        simp only [List.tail_cons]
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have h2 := t₂.last_eq
        simpa [ht₂] using h2
  inv := by
    intro X hX
    rcases List.mem_append.mp hX with h1 | h2
    · exact t₁.inv X h1
    · exact t₂.inv X (List.mem_of_mem_tail h2)
  step_valid := by
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < t₁.configs.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact t₁.step_valid i hlt
    · by_cases heq : i + 1 = t₁.configs.length
      · have hi_lt : i < t₁.configs.length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (le_of_eq heq.symm)]
        have htail_lt : 0 < t₂.configs.tail.length := by omega
        have hlen2 : 1 < t₂.configs.length := by
          rw [List.length_tail] at htail_lt
          omega
        have hleft : t₁.configs[i] = t₂.configs[0] := by
          have h1 : t₁.configs[i] = t₁.configs.getLast t₁.nonempty := by
            rw [List.getLast_eq_getElem]
            congr 1; omega
          have h2 : t₂.configs[0] = t₂.configs.head t₂.nonempty := by
            rw [List.head_eq_getElem]
          rw [h1, h2, t₁.last_eq, t₂.head_eq]
        have hright : t₂.configs.tail[i + 1 - t₁.configs.length]'(by omega) = t₂.configs[1] := by
          simp [heq]
        rw [hleft, hright]
        exact t₂.step_valid 0 hlen2
      · have hge : t₁.configs.length ≤ i := by omega
        rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
        set j := i - t₁.configs.length
        have hj : j + 1 + 1 < t₂.configs.length := by
          rw [List.length_tail] at hi
          omega
        have h1 : t₂.configs.tail[j]'(by omega) = t₂.configs[j + 1] := by simp
        have h2 : t₂.configs.tail[i + 1 - t₁.configs.length]'(by omega) = t₂.configs[j + 2] := by
          have hidx : i + 1 - t₁.configs.length = j + 1 := by omega
          simp [hidx]
        rw [h1, h2]
        exact t₂.step_valid (j + 1) hj

theorem CPTrace.size_trans {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M₁ M₂ M₃ : Finset (LinIneq σ)}
    (t₁ : CPTrace F P M₁ M₂) (t₂ : CPTrace F P M₂ M₃) :
    (t₁.trans t₂).size = t₁.size + t₂.size := by
  unfold CPTrace.size CPTrace.trans
  simp only [List.length_append, List.length_tail]
  have h1 : 0 < t₁.configs.length := List.length_pos_of_ne_nil t₁.nonempty
  have h2 : 0 < t₂.configs.length := List.length_pos_of_ne_nil t₂.nonempty
  omega

/-- Monotonicity of traces in the axiom set `F` and configuration invariant `P`. -/
def CPTrace.mono {F F' : Finset (LinIneq σ)} {P P' : Finset (LinIneq σ) → Prop}
    {M₁ M₂ : Finset (LinIneq σ)}
    (hFF' : F ⊆ F') (hPP' : ∀ M, P M → P' M)
    (t : CPTrace F P M₁ M₂) : CPTrace F' P' M₁ M₂ where
  configs := t.configs
  nonempty := t.nonempty
  head_eq := t.head_eq
  last_eq := t.last_eq
  inv := fun M hM ↦ hPP' M (t.inv M hM)
  step_valid := by
    intro i hi
    rcases t.step_valid i hi with ⟨J, hJF, hins⟩ | hinf | hsub
    · exact Or.inl ⟨J, hFF' hJF, hins⟩
    · exact Or.inr (Or.inl hinf)
    · exact Or.inr (Or.inr hsub)

theorem CPTrace.size_mono {F F' : Finset (LinIneq σ)} {P P' : Finset (LinIneq σ) → Prop}
    {M₁ M₂ : Finset (LinIneq σ)}
    (hFF' : F ⊆ F') (hPP' : ∀ M, P M → P' M)
    (t : CPTrace F P M₁ M₂) : (t.mono hFF' hPP').size = t.size := by rfl

/-- Frame rule with assumption registers: a trace from `F ∪ K` satisfying invariant `P` lifts to a
trace from `F` alone with `K` permanently held on the blackboard (`M ↦ K ∪ M`). Every download of
an axiom `J ∈ K` becomes a zero-register no-op since `J` is already present in `K`. -/
noncomputable def CPTrace.frameWithAxioms {F K : Finset (LinIneq σ)}
    {P P' : Finset (LinIneq σ) → Prop} {M₁ M₂ : Finset (LinIneq σ)}
    (hP : ∀ M, P M → P' (by classical exact K ∪ M))
    (t : CPTrace (by classical exact F ∪ K) P M₁ M₂) :
    CPTrace F P' (by classical exact K ∪ M₁) (by classical exact K ∪ M₂) := by
  classical
  refine
    { configs := t.configs.map (fun M ↦ K ∪ M)
      nonempty := by simp [t.nonempty]
      head_eq := by rw [List.head_map, t.head_eq]
      last_eq := by rw [List.getLast_map, t.last_eq]
      inv := ?_
      step_valid := ?_ }
  · intro X hX
    rcases List.mem_map.mp hX with ⟨M, hM, rfl⟩
    exact hP M (t.inv M hM)
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    rcases t.step_valid i hi with ⟨J, hJFK, hins⟩ | ⟨J, hinf, hins⟩ | hsub
    · rcases Finset.mem_union.mp hJFK with hJF | hJK
      · refine Or.inl ⟨J, hJF, fun I ↦ ?_⟩
        simp only [Finset.mem_union, hins I]
        tauto
      · refine Or.inr (Or.inr ?_)
        intro I hI
        rcases Finset.mem_union.mp hI with hIK | hIM'
        · exact Finset.mem_union_left _ hIK
        · rcases (hins I).mp hIM' with rfl | hIM
          · exact Finset.mem_union_left _ hJK
          · exact Finset.mem_union_right _ hIM
    · refine Or.inr (Or.inl ⟨J, hinf.mono Finset.subset_union_right, fun I ↦ ?_⟩)
      simp only [Finset.mem_union, hins I]
      tauto
    · exact Or.inr (Or.inr (Finset.union_subset_union_right hsub))

theorem CPTrace.size_frameWithAxioms {F K : Finset (LinIneq σ)}
    {P P' : Finset (LinIneq σ) → Prop} {M₁ M₂ : Finset (LinIneq σ)}
    (hP : ∀ M, P M → P' (by classical exact K ∪ M))
    (t : CPTrace (by classical exact F ∪ K) P M₁ M₂) :
    (t.frameWithAxioms hP).size = t.size := by
  classical
  unfold CPTrace.size CPTrace.frameWithAxioms
  simp

/-- Convert a trace starting at `∅` into a `CPSpaceDeriv`. -/
def CPTrace.toCPSpaceDeriv {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M : Finset (LinIneq σ)} (t : CPTrace F P ∅ M) : CPSpaceDeriv F where
  configs := t.configs
  nonempty := t.nonempty
  start_empty := t.head_eq
  step_valid := t.step_valid

theorem CPTrace.toCPSpaceDeriv_proves {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M : Finset (LinIneq σ)} (t : CPTrace F P ∅ M) {I : LinIneq σ} (hI : I ∈ M) :
    t.toCPSpaceDeriv.Proves I := by
  unfold CPSpaceDeriv.Proves CPTrace.toCPSpaceDeriv
  simpa [t.last_eq] using hI

theorem CPTrace.toCPSpaceDeriv_size {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M : Finset (LinIneq σ)} (t : CPTrace F P ∅ M) :
    t.toCPSpaceDeriv.size = t.size := by rfl

theorem CPTrace.toCPSpaceDeriv_inv {F : Finset (LinIneq σ)} {P : Finset (LinIneq σ) → Prop}
    {M : Finset (LinIneq σ)} (t : CPTrace F P ∅ M) :
    ∀ X ∈ t.toCPSpaceDeriv.configs, P X :=
  t.inv

theorem CPTrace.toCPSpaceDeriv_isRefutation {F : Finset (LinIneq σ)}
    {P : Finset (LinIneq σ) → Prop} {M : Finset (LinIneq σ)}
    (t : CPTrace F P ∅ M) (h : LinIneq.zeroLeOne ∈ M) :
    t.toCPSpaceDeriv.IsRefutation :=
  t.toCPSpaceDeriv_proves h

theorem CPTrace.toCPSpaceDeriv_ineqSpace_le {F : Finset (LinIneq σ)}
    {P : Finset (LinIneq σ) → Prop} {M : Finset (LinIneq σ)} {s : ℕ}
    (t : CPTrace F P ∅ M) (hs : ∀ X, P X → X.card ≤ s) :
    t.toCPSpaceDeriv.ineqSpace ≤ s :=
  (t.toCPSpaceDeriv.ineqSpace_le_iff s).mpr fun X hX ↦ hs X (t.toCPSpaceDeriv_inv X hX)

theorem CPTrace.toCPSpaceDeriv_coeffBounded {F : Finset (LinIneq σ)}
    {P : Finset (LinIneq σ) → Prop} {M : Finset (LinIneq σ)} {k : ℕ}
    (t : CPTrace F P ∅ M) (hk : ∀ X, P X → ∀ I ∈ X, CoeffBounded k I) :
    t.toCPSpaceDeriv.CoeffBounded k :=
  fun X hX I hI ↦ hk X (t.toCPSpaceDeriv_inv X hX) I hI

/-- **Lemma 2.1 (Part 1, in-place inference with 1 free register)**: given configuration `M`
containing `I` and an inference `J` from `M`, we can replace `I` by `J` using at most
`M.card + 1` registers (1 free register) in 2 steps, preserving any inequality predicate `Q`
satisfied by `M` and `J`. -/
noncomputable def lemma_2_1_inPlace {F : Finset (LinIneq σ)} {Q : LinIneq σ → Prop}
    {M : Finset (LinIneq σ)} {I J : LinIneq σ}
    (hM : ∀ X ∈ M, Q X) (hJ : Q J) (hinf : IsCPInference M J) :
    CPTrace F (fun X ↦ X.card ≤ M.card + 1 ∧ ∀ Y ∈ X, Q Y)
      M (by classical exact insert J (M.erase I)) := by
  classical
  have h1 : CPTrace F (fun X ↦ X.card ≤ M.card + 1 ∧ ∀ Y ∈ X, Q Y) M (insert J M) :=
    CPTrace.single (Or.inr (Or.inl ⟨J, hinf, isInsertConfig_insert M J⟩))
      ⟨Nat.le_succ _, hM⟩
      ⟨Finset.card_insert_le J M, fun Y hY ↦ by
        rcases Finset.mem_insert.mp hY with rfl | hYM
        · exact hJ
        · exact hM Y hYM⟩
  have hsub : insert J (M.erase I) ⊆ insert J M :=
    Finset.insert_subset_insert J (Finset.erase_subset I M)
  have h2 : CPTrace F (fun X ↦ X.card ≤ M.card + 1 ∧ ∀ Y ∈ X, Q Y)
      (insert J M) (insert J (M.erase I)) :=
    CPTrace.single (Or.inr (Or.inr hsub))
      ⟨Finset.card_insert_le J M, fun Y hY ↦ by
        rcases Finset.mem_insert.mp hY with rfl | hYM
        · exact hJ
        · exact hM Y hYM⟩
      ⟨(Finset.card_le_card hsub).trans (Finset.card_insert_le J M), fun Y hY ↦ by
        rcases Finset.mem_insert.mp (hsub hY) with rfl | hYM
        · exact hJ
        · exact hM Y hYM⟩
  exact h1.trans h2

/-- **Lemma 2.1 (Part 2, single axiom addition with 2 free registers)**: adding `s • A`
(`s > 0`, `A ∈ F` or a Boolean axiom) to a register holding `I` using 2 free registers
(total space at most `3` on `{I}`), taking 3 steps. -/
noncomputable def lemma_2_1_add_axiom {F : Finset (LinIneq σ)} {Q : LinIneq σ → Prop}
    {I A : LinIneq σ} {s : ℕ} (hs : 0 < s)
    (hA : A ∈ F ∨ IsBoolAxiom A)
    (hQI : Q I) (hQA : Q A) (hQsum : Q (I + (s : ℤ) • A)) :
    CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y)
      {I} {I + (s : ℤ) • A} := by
  classical
  let M0 : Finset (LinIneq σ) := {I}
  let M1 : Finset (LinIneq σ) := insert A M0
  let M2 : Finset (LinIneq σ) := insert (I + (s : ℤ) • A) M1
  let M3 : Finset (LinIneq σ) := {I + (s : ℤ) • A}
  have hP0 : M0.card ≤ 3 ∧ ∀ Y ∈ M0, Q Y :=
    ⟨by simp [M0], fun Y hY ↦ by simp only [M0, Finset.mem_singleton] at hY; subst hY; exact hQI⟩
  have hP1 : M1.card ≤ 3 ∧ ∀ Y ∈ M1, Q Y :=
    ⟨(Finset.card_insert_le A M0).trans (by simp [M0]), fun Y hY ↦ by
      rcases Finset.mem_insert.mp hY with rfl | hYI
      · exact hQA
      · exact hP0.2 Y hYI⟩
  have hstep1 : IsCPStep F M0 M1 := by
    rcases hA with hAF | hAb
    · exact Or.inl ⟨A, hAF, isInsertConfig_insert M0 A⟩
    · exact Or.inr (Or.inl ⟨A, Or.inl hAb, isInsertConfig_insert M0 A⟩)
  have hcomb : IsPosLinComb M1 (I + (s : ℤ) • A) := by
    have h := IsPosLinComb.add_smul (M := M1)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self I))
      (Finset.mem_insert_self A M0) Nat.one_pos hs
    have heq : ((1 : ℕ) : ℤ) • I + (s : ℤ) • A = I + (s : ℤ) • A := by ext x <;> simp
    rwa [heq] at h
  have hcard1 : M1.card ≤ 2 := (Finset.card_insert_le A M0).trans (by simp [M0])
  have hP2 : M2.card ≤ 3 ∧ ∀ Y ∈ M2, Q Y :=
    ⟨(Finset.card_insert_le _ M1).trans (Nat.succ_le_succ hcard1), fun Y hY ↦ by
      rcases Finset.mem_insert.mp hY with rfl | hY1
      · exact hQsum
      · exact hP1.2 Y hY1⟩
  have hP3 : M3.card ≤ 3 ∧ ∀ Y ∈ M3, Q Y :=
    ⟨by simp [M3], fun Y hY ↦ by
      simp only [M3, Finset.mem_singleton] at hY; subst hY; exact hQsum⟩
  have hstep2 : IsCPStep F M1 M2 :=
    Or.inr (Or.inl ⟨I + (s : ℤ) • A, Or.inr (Or.inl hcomb), isInsertConfig_insert M1 _⟩)
  have hstep3 : IsCPStep F M2 M3 :=
    Or.inr (Or.inr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ M1)))
  exact ((CPTrace.single hstep1 hP0 hP1).trans
    (CPTrace.single hstep2 hP1 hP2)).trans
    (CPTrace.single hstep3 hP2 hP3)

/-- **Lemma 2.1 (Part 2, arbitrary positive linear combination of axioms with 2 free registers)**:
adding a list `terms` of positive multiples `s • A` of axioms (`A ∈ F` or Boolean axioms) to a
register holding `I` using 2 free registers (total space at most `3`), preserving invariant `Q`
whenever every axiom and partial sum satisfies `Q`. -/
noncomputable def lemma_2_1_add_axioms {F : Finset (LinIneq σ)} {Q : LinIneq σ → Prop}
    (I : LinIneq σ) :
    (terms : List (ℕ × LinIneq σ)) →
    (hQI : Q I) →
    (ht : ∀ p ∈ terms, 0 < p.1 ∧ (p.2 ∈ F ∨ IsBoolAxiom p.2) ∧ Q p.2) →
    (hpartial : ∀ k ≤ terms.length,
      Q ((terms.take k).foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I)) →
    CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y)
      {I} {terms.foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I}
  | [], hQI, _, _ =>
    CPTrace.refl ⟨by simp, fun Y hY ↦ by
      simp only [Finset.mem_singleton] at hY; subst hY; exact hQI⟩
  | p :: rest, hQI, ht, hpartial =>
    let hp := ht p List.mem_cons_self
    have hI' : Q (I + (p.1 : ℤ) • p.2) :=
      Eq.mp (congrArg Q (List.foldl_cons ..)) (hpartial 1 (Nat.succ_le_succ (Nat.zero_le _)))
    have hrest : ∀ k ≤ rest.length,
        Q ((rest.take k).foldl (fun acc q ↦ acc + (q.1 : ℤ) • q.2) (I + (p.1 : ℤ) • p.2)) :=
      fun k hk ↦ Eq.mp (congrArg Q (by simp only [List.take_succ_cons, List.foldl_cons]))
        (hpartial (k + 1) (Nat.succ_le_succ hk))
    (lemma_2_1_add_axiom (F := F) (Q := Q) hp.1 hp.2.1 hQI hp.2.2 hI').trans
      (lemma_2_1_add_axioms (I + (p.1 : ℤ) • p.2) rest hI'
        (fun q hq ↦ ht q (List.mem_cons_of_mem p hq)) hrest)

theorem size_lemma_2_1_add_axiom {F : Finset (LinIneq σ)} {Q : LinIneq σ → Prop}
    {I A : LinIneq σ} {s : ℕ} (hs : 0 < s) (hA : A ∈ F ∨ IsBoolAxiom A)
    (hQI : Q I) (hQA : Q A) (hQsum : Q (I + (s : ℤ) • A)) :
    (lemma_2_1_add_axiom (F := F) (Q := Q) hs hA hQI hQA hQsum).size = 3 := by
  simp only [lemma_2_1_add_axiom, CPTrace.size, CPTrace.trans, CPTrace.single,
    List.tail_cons, List.cons_append, List.nil_append, List.length_cons, List.length_nil]

theorem size_lemma_2_1_add_axioms {F : Finset (LinIneq σ)} {Q : LinIneq σ → Prop}
    (I : LinIneq σ) (terms : List (ℕ × LinIneq σ))
    (hQI : Q I)
    (ht : ∀ p ∈ terms, 0 < p.1 ∧ (p.2 ∈ F ∨ IsBoolAxiom p.2) ∧ Q p.2)
    (hpartial : ∀ k ≤ terms.length,
      Q ((terms.take k).foldl (fun acc p ↦ acc + (p.1 : ℤ) • p.2) I)) :
    (lemma_2_1_add_axioms (F := F) (Q := Q) I terms hQI ht hpartial).size = 3 * terms.length := by
  induction terms generalizing I with
  | nil =>
    simp [lemma_2_1_add_axioms, CPTrace.size_refl]
  | cons p rest ih =>
    let hp := ht p List.mem_cons_self
    have hI' : Q (I + (p.1 : ℤ) • p.2) :=
      Eq.mp (congrArg Q (List.foldl_cons ..)) (hpartial 1 (Nat.succ_le_succ (Nat.zero_le _)))
    have hrest : ∀ k ≤ rest.length,
        Q ((rest.take k).foldl (fun acc q ↦ acc + (q.1 : ℤ) • q.2) (I + (p.1 : ℤ) • p.2)) :=
      fun k hk ↦ Eq.mp (congrArg Q (by simp only [List.take_succ_cons, List.foldl_cons]))
        (hpartial (k + 1) (Nat.succ_le_succ hk))
    have htr := CPTrace.size_trans
      (lemma_2_1_add_axiom (F := F) (Q := Q) hp.1 hp.2.1 hQI hp.2.2 hI')
      (lemma_2_1_add_axioms (I + (p.1 : ℤ) • p.2) rest hI'
        (fun q hq ↦ ht q (List.mem_cons_of_mem p hq)) hrest)
    rw [size_lemma_2_1_add_axiom, ih] at htr
    change _ = 3 * (rest.length + 1)
    have heq : (lemma_2_1_add_axioms (F := F) (Q := Q) I (p :: rest) hQI ht hpartial).size =
        ((lemma_2_1_add_axiom (F := F) (Q := Q) hp.1 hp.2.1 hQI hp.2.2 hI').trans
          (lemma_2_1_add_axioms (I + (p.1 : ℤ) • p.2) rest hI'
            (fun q hq ↦ ht q (List.mem_cons_of_mem p hq)) hrest)).size := rfl
    rw [heq, htr]
    omega

end TracesAndLemma21

end Papers.lipics_ccc_2015_433
