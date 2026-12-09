module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajicek, "Extended Nullstellensatz proof systems", arXiv:2301.10617, https://arxiv.org/abs/2301.10617.
   Original paper copyright (c) 2023 the author(s), licensed under CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_433.Prerequisites.Logic.ProofComplexity.Nullstellensatz
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting Planes and Polynomial Calculus Proof Systems

Sequential DAG Cutting Planes (`CP`) over integer linear inequalities on Boolean variables and
Polynomial Calculus (`PC`) over multivariate polynomial rings:

1. **Cutting Planes (`ProofComplexity.CuttingPlanes`)**:
   - Integer linear inequalities `LinIneq σ` ($\sum_x c_x x \ge b$) with `add`, `smul`,
     Chvátal–Gomory division `divCeil`, `zeroLeOne` ($0 \ge 1$), clause encoding `clauseToLinIneq`,
     semantic evaluation `eval`, and rule soundness (`eval_add`, `eval_smul`, `eval_divCeil`,
     `not_eval_zeroLeOne`).
   - Sequential DAG Cutting Planes derivations `CPProof F` with `size`, `Proves`, `IsRefutation`,
     `CPProof.sound`, and `CPProof.IsRefutation.unsatisfiable`.
   - The Cutting Planes pigeonhole principle `phpCP n` ($\mathrm{PHP}_{n+1}^n$), its
     unsatisfiability `phpCP_unsatisfiable n`, and an explicit constructive polynomial-size
     Cook–Coullard–Turán refutation `exists_cpRefutation_php n` of size at most $4(n + 1)^3 + 4$.
2. **Polynomial Calculus (`ProofComplexity.PolynomialCalculus`)**:
   - Sequential DAG Polynomial Calculus derivations `PCProof R F` extending `Nullstellensatz` with
     `size`, `degree`, `Proves`, `IsRefutation`, and semantic soundness `PCProof.sound` /
     `PCProof.IsRefutation.isUnsolvable`.
   - Degree-preserving simulation `ProofComplexity.NSRefutation.toPCProof` of Nullstellensatz
     refutations in Polynomial Calculus (`π.degree ≤ max L.degree 2`) and an unconditional
     non-degenerate witness `exists_pcRefutation_witness`.

## Main declarations

* `ProofComplexity.CuttingPlanes.LinIneq`, `LinIneq.instAdd`, `LinIneq.instSMulInt`,
  `LinIneq.divCeil`, `LinIneq.zeroLeOne`, `LinIneq.eval`, `clauseToLinIneq`, `CPProof`,
  `phpCP`, `phpCP_unsatisfiable`, `exists_cpRefutation_php`
* `ProofComplexity.PolynomialCalculus.PCProof`, `PCProof.sound`,
  `PCProof.IsRefutation.isUnsolvable`, `ProofComplexity.NSRefutation.toPCProof`,
  `exists_pcRefutation_witness`
-/

public section

namespace ProofComplexity

/-! ### 1. Cutting Planes (`CP`) -/

namespace CuttingPlanes

section LinIneq

/-- An integer linear inequality $\sum_{x} c_x x \ge b$ over Boolean variables `σ`. -/
@[ext]
structure LinIneq (σ : Type*) where
  /-- Integer variable coefficients $c : \sigma \to_0 \mathbb{Z}$. -/
  coeff : σ →₀ ℤ
  /-- Integer right-hand side bound $b \in \mathbb{Z}$. -/
  rhs : ℤ

variable {σ : Type*}

/-- Pointwise addition of two integer linear inequalities. -/
@[expose] noncomputable def LinIneq.add (I₁ I₂ : LinIneq σ) : LinIneq σ :=
  ⟨I₁.coeff + I₂.coeff, I₁.rhs + I₂.rhs⟩

/-- Integer scalar multiplication of an integer linear inequality. -/
@[expose] noncomputable def LinIneq.smul (c : ℤ) (I : LinIneq σ) : LinIneq σ :=
  ⟨c • I.coeff, c * I.rhs⟩

/-- Chvátal–Gomory division by `c > 0`, rounding `rhs` up via `(I.rhs + c - 1) / c`. -/
@[expose] noncomputable def LinIneq.divCeil (I : LinIneq σ) (c : ℤ) : LinIneq σ :=
  ⟨I.coeff.mapRange (· / c) (Int.zero_ediv c), (I.rhs + c - 1) / c⟩

/-- The contradictory integer linear inequality $0 \ge 1$ (`⟨0, 1⟩`). -/
@[expose] def LinIneq.zeroLeOne : LinIneq σ := ⟨0, 1⟩

noncomputable instance LinIneq.instAdd : Add (LinIneq σ) := ⟨LinIneq.add⟩

noncomputable instance LinIneq.instSMulInt : SMul ℤ (LinIneq σ) := ⟨LinIneq.smul⟩

theorem LinIneq.add_def (I₁ I₂ : LinIneq σ) :
    I₁ + I₂ = ⟨I₁.coeff + I₂.coeff, I₁.rhs + I₂.rhs⟩ := rfl

theorem LinIneq.smul_def (c : ℤ) (I : LinIneq σ) : c • I = ⟨c • I.coeff, c * I.rhs⟩ := rfl

theorem LinIneq.divCeil_def (I : LinIneq σ) (c : ℤ) :
    I.divCeil c = ⟨I.coeff.mapRange (· / c) (Int.zero_ediv c), (I.rhs + c - 1) / c⟩ := rfl

theorem LinIneq.zeroLeOne_def : (LinIneq.zeroLeOne : LinIneq σ) = ⟨0, 1⟩ := rfl

@[simp, grind =] theorem LinIneq.coeff_add (I₁ I₂ : LinIneq σ) :
    (I₁ + I₂).coeff = I₁.coeff + I₂.coeff := rfl

@[simp, grind =] theorem LinIneq.rhs_add (I₁ I₂ : LinIneq σ) :
    (I₁ + I₂).rhs = I₁.rhs + I₂.rhs := rfl

@[simp, grind =] theorem LinIneq.coeff_smul (c : ℤ) (I : LinIneq σ) :
    (c • I).coeff = c • I.coeff := rfl

@[simp, grind =] theorem LinIneq.rhs_smul (c : ℤ) (I : LinIneq σ) :
    (c • I).rhs = c * I.rhs := rfl

@[simp, grind =] theorem LinIneq.coeff_divCeil (I : LinIneq σ) (c : ℤ) (x : σ) :
    (I.divCeil c).coeff x = I.coeff x / c := rfl

@[simp, grind =] theorem LinIneq.rhs_divCeil (I : LinIneq σ) (c : ℤ) :
    (I.divCeil c).rhs = (I.rhs + c - 1) / c := rfl

@[simp, grind =] theorem LinIneq.coeff_zeroLeOne : (LinIneq.zeroLeOne : LinIneq σ).coeff = 0 := rfl

@[simp, grind =] theorem LinIneq.rhs_zeroLeOne : (LinIneq.zeroLeOne : LinIneq σ).rhs = 1 := rfl

/-- Semantic evaluation of `I : LinIneq σ` under `a : σ → Bool`:
$\sum_{x \in \mathrm{supp}(I.\mathrm{coeff})} I.\mathrm{coeff}(x) \cdot [a(x)] \ge I.\mathrm{rhs}$.
-/
@[expose] def LinIneq.eval (a : σ → Bool) (I : LinIneq σ) : Prop :=
  (∑ x ∈ I.coeff.support, I.coeff x * (if a x then 1 else 0)) ≥ I.rhs

theorem LinIneq.eval_def (a : σ → Bool) (I : LinIneq σ) :
    I.eval a ↔ (∑ x ∈ I.coeff.support, I.coeff x * (if a x then 1 else 0)) ≥ I.rhs := Iff.rfl

private def evalLHS (a : σ → Bool) (f : σ →₀ ℤ) : ℤ :=
  f.sum fun x k ↦ k * (if a x then 1 else 0)

private lemma evalLHS_add (a : σ → Bool) (f g : σ →₀ ℤ) :
    evalLHS a (f + g) = evalLHS a f + evalLHS a g :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private lemma evalLHS_smul (a : σ → Bool) (c : ℤ) (f : σ →₀ ℤ) :
    evalLHS a (c • f) = c * evalLHS a f := by
  unfold evalLHS
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma evalLHS_single (a : σ → Bool) (x : σ) (c : ℤ) :
    evalLHS a (Finsupp.single x c) = c * (if a x then 1 else 0) :=
  Finsupp.sum_single_index (by simp)

private lemma evalLHS_finset_sum {ι : Type*} (a : σ → Bool) (s : Finset ι) (f : ι → σ →₀ ℤ) :
    evalLHS a (∑ i ∈ s, f i) = ∑ i ∈ s, evalLHS a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalLHS]
  | insert i s hi ih => rw [Finset.sum_insert hi, evalLHS_add, ih, Finset.sum_insert hi]

/-- Addition of integer linear inequalities preserves semantic truth under any assignment. -/
theorem LinIneq.eval_add {a : σ → Bool} {I₁ I₂ : LinIneq σ}
    (h₁ : I₁.eval a) (h₂ : I₂.eval a) : (I₁ + I₂).eval a := by
  change evalLHS a I₁.coeff ≥ I₁.rhs at h₁; change evalLHS a I₂.coeff ≥ I₂.rhs at h₂
  change evalLHS a (I₁.coeff + I₂.coeff) ≥ I₁.rhs + I₂.rhs; rw [evalLHS_add]; linarith

/-- Nonnegative integer scaling of an integer linear inequality preserves semantic truth. -/
theorem LinIneq.eval_smul {a : σ → Bool} {c : ℤ} {I : LinIneq σ}
    (hc : 0 ≤ c) (hI : I.eval a) : (c • I).eval a := by
  change evalLHS a I.coeff ≥ I.rhs at hI
  change evalLHS a (c • I.coeff) ≥ c * I.rhs; rw [evalLHS_smul]
  exact mul_le_mul_of_nonneg_left hI hc

/-- Chvátal–Gomory division by `c > 0` preserves semantic truth when `c ∣ I.coeff x` for all `x`.
-/
theorem LinIneq.eval_divCeil {a : σ → Bool} {I : LinIneq σ} {c : ℤ}
    (hc : 0 < c) (hdiv : ∀ x, c ∣ I.coeff x) (hI : I.eval a) : (I.divCeil c).eval a := by
  change evalLHS a I.coeff ≥ I.rhs at hI
  change evalLHS a (I.coeff.mapRange (· / c) (Int.zero_ediv c)) ≥ (I.rhs + c - 1) / c
  set k := evalLHS a (I.coeff.mapRange (· / c) (Int.zero_ediv c))
  have hmul : c * k = evalLHS a I.coeff := by
    dsimp only [k, evalLHS]
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, Int.mul_ediv_cancel' (hdiv x)]
  have h3 : (c * k + (c - 1)) / c = k := by
    rw [Int.mul_add_ediv_left k (c - 1) (ne_of_gt hc),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  exact (Int.ediv_le_ediv hc (by omega : I.rhs + c - 1 ≤ c * k + (c - 1))).trans_eq h3

/-- Equivalence `LinIneq.zeroLeOne.eval a ↔ False`. -/
@[simp, grind =] theorem LinIneq.eval_zeroLeOne_iff (a : σ → Bool) :
    (LinIneq.zeroLeOne : LinIneq σ).eval a ↔ False := by simp [LinIneq.eval]

/-- The contradictory inequality `LinIneq.zeroLeOne` ($0 \ge 1$) is false under every assignment. -/
theorem LinIneq.not_eval_zeroLeOne (a : σ → Bool) :
    ¬ (LinIneq.zeroLeOne : LinIneq σ).eval a := by simp

/-- Linear inequality encoding a propositional clause with positive literals `posVars` and negative
literals `negVars`: $\sum_{x \in P} x - \sum_{x \in N} x \ge 1 - |N|$. -/
@[expose] noncomputable def clauseToLinIneq (posVars negVars : Finset σ) : LinIneq σ where
  coeff := (∑ x ∈ posVars, Finsupp.single x 1) + (∑ x ∈ negVars, Finsupp.single x (-1))
  rhs := 1 - (negVars.card : ℤ)

theorem clauseToLinIneq_def (posVars negVars : Finset σ) :
    clauseToLinIneq posVars negVars =
      ⟨(∑ x ∈ posVars, Finsupp.single x 1) + (∑ x ∈ negVars, Finsupp.single x (-1)),
        1 - (negVars.card : ℤ)⟩ := rfl

/-- Semantic equivalence of `clauseToLinIneq posVars negVars` with clause satisfaction. -/
@[simp, grind =] theorem eval_clauseToLinIneq (a : σ → Bool) (posVars negVars : Finset σ) :
    (clauseToLinIneq posVars negVars).eval a ↔
      (∃ x ∈ posVars, a x = true) ∨ (∃ x ∈ negVars, a x = false) := by
  change evalLHS a ((∑ x ∈ posVars, Finsupp.single x 1) +
    ∑ x ∈ negVars, Finsupp.single x (-1)) ≥ 1 - (negVars.card : ℤ) ↔ _
  rw [evalLHS_add, evalLHS_finset_sum, evalLHS_finset_sum]
  simp only [evalLHS_single, one_mul, neg_one_mul]
  have hsub : ∀ x : σ, -(if a x then (1 : ℤ) else 0) = (if a x then (0 : ℤ) else 1) - 1 :=
    fun x ↦ by cases a x <;> decide
  simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  set sp := ∑ x ∈ posVars, if a x then (1 : ℤ) else 0
  set sn := ∑ x ∈ negVars, if a x then (0 : ℤ) else 1
  have hsp : 0 ≤ sp := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
  have hsn : 0 ≤ sn := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
  have hp : sp = 0 ↔ ∀ x ∈ posVars, a x ≠ true := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by split_ifs <;> omega]; simp
  have hn : sn = 0 ↔ ∀ x ∈ negVars, a x ≠ false := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by split_ifs <;> omega]; simp
  have h1 : sp + (sn - negVars.card) ≥ 1 - (negVars.card : ℤ) ↔ ¬ (sp = 0 ∧ sn = 0) := by omega
  rw [h1, hp, hn]; constructor
  · intro h; by_cases hp' : ∃ x ∈ posVars, a x = true
    · exact Or.inl hp'
    · push Not at hp'; exact Or.inr <| by by_contra hn'; push Not at hn'; exact h ⟨hp', hn'⟩
  · rintro (⟨x, hx, hax⟩ | ⟨x, hx, hax⟩) ⟨hpos, hneg⟩
    · exact absurd hax (hpos x hx)
    · exact absurd hax (hneg x hx)

/-- Satisfiability of a finite set of integer linear inequalities over Boolean variables. -/
def IsSatisfiable (F : Finset (LinIneq σ)) : Prop := ∃ a : σ → Bool, ∀ I ∈ F, I.eval a

@[simp, grind =] theorem isSatisfiable_iff {F : Finset (LinIneq σ)} :
    IsSatisfiable F ↔ ∃ a : σ → Bool, ∀ I ∈ F, I.eval a := Iff.rfl

/-- Unsatisfiability of a finite set of integer linear inequalities over Boolean variables. -/
def IsUnsatisfiable (F : Finset (LinIneq σ)) : Prop := ¬ IsSatisfiable F

@[simp, grind =] theorem isUnsatisfiable_iff {F : Finset (LinIneq σ)} :
    IsUnsatisfiable F ↔ ¬ IsSatisfiable F := Iff.rfl

end LinIneq

section CPProof

variable {σ : Type*}

/-- Sequential DAG Cutting Planes (`CP`) derivation from a finite set `F` of integer linear
inequalities: axioms in `F`, nonnegative integer linear combinations, or Chvátal–Gomory division.
-/
structure CPProof (F : Finset (LinIneq σ)) where
  /-- Sequence of derived integer linear inequalities. -/
  lines : List (LinIneq σ)
  /-- Justification of each derivation step. -/
  valid : ∀ (k : ℕ) (hk : k < lines.length),
    lines[k] ∈ F ∨
    (∃ (i j : ℕ) (hik : i < k) (hjk : j < k) (c₁ c₂ : ℤ),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      lines[k] = c₁ • (lines[i]'(lt_trans hik hk)) + c₂ • (lines[j]'(lt_trans hjk hk))) ∨
    (∃ (i : ℕ) (hik : i < k) (c : ℤ),
      0 < c ∧ (∀ x : σ, c ∣ (lines[i]'(lt_trans hik hk)).coeff x) ∧
      lines[k] = (lines[i]'(lt_trans hik hk)).divCeil c)

namespace CPProof

variable {F : Finset (LinIneq σ)}

/-- Number of lines in a Cutting Planes proof. -/
@[expose] def size (π : CPProof F) : ℕ := π.lines.length

theorem size_def (π : CPProof F) : π.size = π.lines.length := rfl

/-- Predicate asserting that `π` derives inequality `I`. -/
@[expose] def Proves (π : CPProof F) (I : LinIneq σ) : Prop := I ∈ π.lines

theorem proves_def (π : CPProof F) (I : LinIneq σ) : π.Proves I ↔ I ∈ π.lines := Iff.rfl

/-- Predicate asserting that `π` is a Cutting Planes refutation (deriving `0 ≥ 1`). -/
@[expose] def IsRefutation (π : CPProof F) : Prop := (LinIneq.zeroLeOne : LinIneq σ) ∈ π.lines

theorem isRefutation_def (π : CPProof F) :
    π.IsRefutation ↔ (LinIneq.zeroLeOne : LinIneq σ) ∈ π.lines := Iff.rfl

/-- Semantic soundness of Cutting Planes derivations: any Boolean assignment satisfying all axioms
in `F` satisfies every derived line in `π`. -/
theorem sound (π : CPProof F) (a : σ → Bool) (hF : ∀ I ∈ F, I.eval a) :
    ∀ I ∈ π.lines, I.eval a := by
  have hidx : ∀ (k : ℕ) (hk : k < π.lines.length), (π.lines[k]).eval a := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; rcases π.valid k hk with hm | ⟨i, j, hi, hj, c₁, c₂, hc₁, hc₂, heq⟩ |
        ⟨i, hi, c, hc, hdiv, heq⟩
      · exact hF _ hm
      · rw [heq]; exact LinIneq.eval_add (LinIneq.eval_smul hc₁ (ih i hi (lt_trans hi hk)))
          (LinIneq.eval_smul hc₂ (ih j hj (lt_trans hj hk)))
      · rw [heq]; exact LinIneq.eval_divCeil hc hdiv (ih i hi (lt_trans hi hk))
  intro I hI; rcases List.mem_iff_getElem.mp hI with ⟨k, hk, rfl⟩; exact hidx k hk

/-- Soundness of Cutting Planes refutations: if `F` admits a refutation, `F` is unsatisfiable. -/
theorem IsRefutation.unsatisfiable {π : CPProof F} (href : π.IsRefutation) :
    IsUnsatisfiable F := fun ⟨a, ha⟩ ↦
  LinIneq.not_eval_zeroLeOne a (π.sound a ha LinIneq.zeroLeOne href)

end CPProof
end CPProof

/-! ### 2. Pigeonhole Principle in Cutting Planes ($\mathrm{PHP}_{n+1}^n$) -/

section PigeonholeCP

/-- Pigeon axiom for pigeon `i : Fin (n + 1)` in Cutting Planes: $\sum_j x_{i, j} \ge 1$. -/
@[expose] noncomputable def phpPigeonIneq (n : ℕ) (i : Fin (n + 1)) :
    LinIneq (Fin (n + 1) × Fin n) where
  coeff := ∑ j : Fin n, Finsupp.single (i, j) 1
  rhs := 1

theorem phpPigeonIneq_def (n : ℕ) (i : Fin (n + 1)) :
    phpPigeonIneq n i = ⟨∑ j : Fin n, Finsupp.single (i, j) 1, 1⟩ := rfl

@[simp, grind =] theorem eval_phpPigeonIneq (n : ℕ) (a : Fin (n + 1) × Fin n → Bool)
    (i : Fin (n + 1)) :
    (phpPigeonIneq n i).eval a ↔ (1 : ℤ) ≤ ∑ j : Fin n, if a (i, j) then (1 : ℤ) else 0 := by
  change evalLHS a (∑ j : Fin n, Finsupp.single (i, j) 1) ≥ 1 ↔ _
  simp [evalLHS_finset_sum, evalLHS_single]

/-- Hole collision axiom for pigeons `i₁, i₂` and hole `j`: $-x_{i_1, j} - x_{i_2, j} \ge -1$. -/
@[expose] noncomputable def phpHoleIneq (n : ℕ) (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    LinIneq (Fin (n + 1) × Fin n) where
  coeff := Finsupp.single (i₁, j) (-1) + Finsupp.single (i₂, j) (-1)
  rhs := -1

theorem phpHoleIneq_def (n : ℕ) (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    phpHoleIneq n i₁ i₂ j = ⟨Finsupp.single (i₁, j) (-1) + Finsupp.single (i₂, j) (-1), -1⟩ := rfl

@[simp, grind =] theorem eval_phpHoleIneq (n : ℕ) (a : Fin (n + 1) × Fin n → Bool)
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    (phpHoleIneq n i₁ i₂ j).eval a ↔ ¬ (a (i₁, j) = true ∧ a (i₂, j) = true) := by
  change evalLHS a (Finsupp.single (i₁, j) (-1) + Finsupp.single (i₂, j) (-1)) ≥ -1 ↔ _
  rw [evalLHS_add, evalLHS_single, evalLHS_single]
  cases a (i₁, j) <;> cases a (i₂, j) <;> decide

/-- The Cutting Planes pigeonhole formula $\mathrm{PHP}_{n+1}^n$ over variables
`Fin (n + 1) × Fin n`. -/
noncomputable def phpCP (n : ℕ) : Finset (LinIneq (Fin (n + 1) × Fin n)) :=
  let _ := Classical.decEq (LinIneq (Fin (n + 1) × Fin n))
  (Finset.univ.image (phpPigeonIneq n)) ∪
    (((Finset.univ : Finset (Fin (n + 1))) ×ˢ Finset.univ).filter
      (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)).biUnion fun p ↦
        Finset.univ.image (phpHoleIneq n p.1 p.2)

/-- Definitional expansion of `phpCP n`. -/
theorem phpCP_def (n : ℕ) :
    phpCP n =
      let _ := Classical.decEq (LinIneq (Fin (n + 1) × Fin n))
      (Finset.univ.image (phpPigeonIneq n)) ∪
        (((Finset.univ : Finset (Fin (n + 1))) ×ˢ Finset.univ).filter
          (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)).biUnion fun p ↦
            Finset.univ.image (phpHoleIneq n p.1 p.2) := by rfl

/-- Membership characterization for `phpCP n`. -/
@[simp, grind =] theorem mem_phpCP_iff (n : ℕ) (I : LinIneq (Fin (n + 1) × Fin n)) :
    I ∈ phpCP n ↔
      (∃ i : Fin (n + 1), I = phpPigeonIneq n i) ∨
        ∃ (i₁ i₂ : Fin (n + 1)) (j : Fin n), i₁ < i₂ ∧ I = phpHoleIneq n i₁ i₂ j := by
  classical
  simp only [phpCP_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, hlt, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i₁, i₂, j, hlt, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i₁, i₂, hlt, j, rfl⟩

theorem phpPigeonIneq_mem_phpCP (n : ℕ) (i : Fin (n + 1)) : phpPigeonIneq n i ∈ phpCP n := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem phpHoleIneq_mem_phpCP {n : ℕ} {i₁ i₂ : Fin (n + 1)} (h : i₁ < i₂) (j : Fin n) :
    phpHoleIneq n i₁ i₂ j ∈ phpCP n := by
  classical
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₁, i₂),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)

section CookCoullardTuran

private lemma finsupp_sum_apply_pt {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

private lemma cpAppend {σ : Type*} {F : Finset (LinIneq σ)} (π : CPProof F) (I : LinIneq σ)
    (hI : I ∈ F ∨
      (∃ (i j : ℕ) (_ : i < π.lines.length) (_ : j < π.lines.length) (c₁ c₂ : ℤ),
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ I = c₁ • π.lines[i] + c₂ • π.lines[j]) ∨
      (∃ (i : ℕ) (_ : i < π.lines.length) (c : ℤ),
        0 < c ∧ (∀ x : σ, c ∣ π.lines[i].coeff x) ∧ I = π.lines[i].divCeil c)) :
    ∃ π' : CPProof F, π'.Proves I ∧ (∀ J, π.Proves J → π'.Proves J) ∧ π'.size = π.size + 1 := by
  refine ⟨⟨π.lines ++ [I], fun k hk ↦ ?_⟩, List.mem_append_right _ (List.mem_singleton_self _),
    fun J hJ ↦ List.mem_append_left [I] hJ, by simp [CPProof.size]⟩
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hk_lt : k < π.lines.length
  · rw [List.getElem_append_left hk_lt]
    rcases π.valid k hk_lt with hm | ⟨i, j, hi, hj, c₁, c₂, hc₁, hc₂, heq⟩ |
      ⟨i, hi, c, hc, hd, heq⟩
    · exact Or.inl hm
    · exact Or.inr (Or.inl ⟨i, j, hi, hj, c₁, c₂, hc₁, hc₂, by
        rw [List.getElem_append_left (lt_trans hi hk_lt),
          List.getElem_append_left (lt_trans hj hk_lt)]; exact heq⟩)
    · exact Or.inr (Or.inr ⟨i, hi, c, hc,
        by rw [List.getElem_append_left (lt_trans hi hk_lt)]; exact hd,
        by rw [List.getElem_append_left (lt_trans hi hk_lt)]; exact heq⟩)
  · have hkeq : k = π.lines.length := by omega
    subst hkeq; simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_singleton]
    rcases hI with hm | ⟨i, j, hi, hj, c₁, c₂, hc₁, hc₂, heq⟩ | ⟨i, hi, c, hc, hd, heq⟩
    · exact Or.inl hm
    · exact Or.inr (Or.inl ⟨i, j, hi, hj, c₁, c₂, hc₁, hc₂,
        by rw [List.getElem_append_left hi, List.getElem_append_left hj]; exact heq⟩)
    · exact Or.inr (Or.inr ⟨i, hi, c, hc,
        by rw [List.getElem_append_left hi]; exact hd,
        by rw [List.getElem_append_left hi]; exact heq⟩)

private lemma cpAppend_comb {σ : Type*} {F : Finset (LinIneq σ)} (π : CPProof F)
    {I₁ I₂ : LinIneq σ} (h₁ : π.Proves I₁) (h₂ : π.Proves I₂) (c₁ c₂ : ℤ) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) :
    ∃ π' : CPProof F, π'.Proves (c₁ • I₁ + c₂ • I₂) ∧
      (∀ J, π.Proves J → π'.Proves J) ∧ π'.size = π.size + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  exact cpAppend π _ (Or.inr (Or.inl ⟨i, j, hi, hj, c₁, c₂, hc₁, hc₂, rfl⟩))

private lemma cpSumPrefix {σ : Type*} {F : Finset (LinIneq σ)} (π : CPProof F)
    {m : ℕ} (f : Fin m → LinIneq σ) (hd : ∀ r : Fin m, π.Proves (f r)) :
    ∀ (k : ℕ) (hk : k < m), ∃ π' : CPProof F,
      π'.Proves ⟨∑ r : Fin (k + 1), (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).coeff,
        ∑ r : Fin (k + 1), (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).rhs⟩ ∧
      (∀ J, π.Proves J → π'.Proves J) ∧ π'.size ≤ π.size + k
  | 0, hk => ⟨π, (by ext <;> simp : f ⟨0, hk⟩ = ⟨∑ r : Fin 1,
      (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).coeff,
      ∑ r : Fin 1, (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).rhs⟩) ▸ hd ⟨0, hk⟩, fun _ h ↦ h, by omega⟩
  | k + 1, hk => by
    obtain ⟨π₁, h₁, hext₁, hsize₁⟩ := cpSumPrefix π f hd k (Nat.lt_of_succ_lt hk)
    obtain ⟨π₂, h₂, hext₂, hsize₂⟩ :=
      cpAppend_comb π₁ h₁ (hext₁ _ (hd ⟨k + 1, hk⟩)) 1 1 zero_le_one zero_le_one
    have hsum : (1 : ℤ) • ⟨∑ r : Fin (k + 1), (f ⟨r.val, lt_of_lt_of_le r.isLt
          (Nat.lt_of_succ_lt hk)⟩).coeff,
        ∑ r : Fin (k + 1), (f ⟨r.val, lt_of_lt_of_le r.isLt (Nat.lt_of_succ_lt hk)⟩).rhs⟩ +
        (1 : ℤ) • f ⟨k + 1, hk⟩ =
        ⟨∑ r : Fin (k + 2), (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).coeff,
          ∑ r : Fin (k + 2), (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).rhs⟩ := by
      ext x
      · simp only [LinIneq.coeff_add, LinIneq.coeff_smul, one_smul, Finsupp.coe_add,
          Pi.add_apply, finsupp_sum_apply_pt]
        rw [Fin.sum_univ_castSucc (fun r : Fin (k + 2) ↦
          (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).coeff x)]; rfl
      · simp only [LinIneq.rhs_add, LinIneq.rhs_smul, one_mul]
        rw [Fin.sum_univ_castSucc (fun r : Fin (k + 2) ↦
          (f ⟨r.val, lt_of_lt_of_le r.isLt hk⟩).rhs)]; rfl
    exact ⟨π₂, hsum ▸ h₂, fun J hJ ↦ hext₂ J (hext₁ J hJ), by omega⟩

private lemma cpPushAxioms {σ : Type*} {F : Finset (LinIneq σ)} (π : CPProof F) :
    ∀ {m : ℕ} (f : Fin m → LinIneq σ) (_hf : ∀ r : Fin m, f r ∈ F),
      ∃ π' : CPProof F, (∀ r : Fin m, π'.Proves (f r)) ∧
        (∀ J, π.Proves J → π'.Proves J) ∧ π'.size ≤ π.size + m
  | 0, _, _ => ⟨π, fun r ↦ Fin.elim0 r, fun _ h ↦ h, by omega⟩
  | m + 1, f, hf => by
    obtain ⟨π₁, hd₁, hext₁, hsize₁⟩ :=
      cpPushAxioms π (fun r : Fin m ↦ f r.castSucc) (fun r ↦ hf r.castSucc)
    obtain ⟨π₂, hlast, hext₂, hsize₂⟩ := cpAppend π₁ (f (Fin.last m)) (Or.inl (hf (Fin.last m)))
    refine ⟨π₂, fun r ↦ Fin.lastCases hlast (fun r' ↦ hext₂ _ (hd₁ r')) r,
      fun J hJ ↦ hext₂ J (hext₁ J hJ), by omega⟩

private lemma cpPushAxiomSum {σ : Type*} {F : Finset (LinIneq σ)} (π : CPProof F)
    {k : ℕ} (f : Fin (k + 1) → LinIneq σ) (hf : ∀ r : Fin (k + 1), f r ∈ F) :
    ∃ π' : CPProof F, π'.Proves ⟨∑ r : Fin (k + 1), (f r).coeff, ∑ r : Fin (k + 1), (f r).rhs⟩ ∧
      (∀ J, π.Proves J → π'.Proves J) ∧ π'.size ≤ π.size + (2 * k + 1) := by
  obtain ⟨π₁, hd₁, hext₁, hsize₁⟩ := cpPushAxioms π f hf
  obtain ⟨π₂, hsum, hext₂, hsize₂⟩ := cpSumPrefix π₁ f hd₁ k (Nat.lt_succ_self k)
  exact ⟨π₂, hsum, fun J hJ ↦ hext₂ J (hext₁ J hJ), by omega⟩

private noncomputable def holePrefixIneq (n k : ℕ) (j : Fin n) : LinIneq (Fin (n + 1) × Fin n) where
  coeff := ∑ i : Fin (n + 1), if i.val ≤ k then Finsupp.single (i, j) (-1) else 0
  rhs := -1

private lemma single_pair_eq {α β M : Type*} [Zero M] [DecidableEq α] [DecidableEq β]
    (a i : α) (b j : β) (v : M) :
    (Finsupp.single (a, b) v) (i, j) = if a = i ∧ b = j then v else 0 := by
  by_cases h : a = i ∧ b = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [Finsupp.single_eq_of_ne (fun hp ↦ h ⟨(Prod.ext_iff.mp hp).1.symm,
      (Prod.ext_iff.mp hp).2.symm⟩), ite_eq_right h]

private lemma sum_ite_le_single {n k : ℕ} (i : Fin (n + 1)) (j j' : Fin n) :
    (∑ x : Fin (n + 1), (if x.val ≤ k then Finsupp.single (x, j) (-1 : ℤ) else 0) (i, j')) =
      if j = j' ∧ i.val ≤ k then -1 else 0 := by
  by_cases h : j = j' ∧ i.val ≤ k
  · rcases h with ⟨rfl, hi⟩
    rw [ite_eq_left ⟨rfl, hi⟩, Finset.sum_eq_single i (fun x _ hxi ↦ by
      split_ifs with hx
      · rw [single_pair_eq, ite_eq_right (fun hp ↦ hxi hp.1)]
      · rfl) (fun hm ↦ False.elim (hm (Finset.mem_univ i)))]; simp [hi]
  · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun x _ ↦ ?_; split_ifs with hx
    · rw [single_pair_eq]; exact ite_eq_right (fun hp : x = i ∧ j = j' ↦ h ⟨hp.2, hp.1 ▸ hx⟩)
    · rfl

private lemma holePrefixIneq_step_coeff {n k : ℕ} (hk : k < n) (j : Fin n) :
    let p_next : Fin (n + 1) := ⟨k + 1, by omega⟩
    let S_coeff : Fin (n + 1) × Fin n →₀ ℤ :=
      ∑ r : Fin (k + 1), (phpHoleIneq n ⟨r.val, by omega⟩ p_next j).coeff
    ((k : ℤ) • (holePrefixIneq n k j).coeff + (1 : ℤ) • S_coeff) =
      ((k + 1 : ℕ) : ℤ) • (holePrefixIneq n (k + 1) j).coeff := by
  intro p_next S_coeff; ext ⟨i, j'⟩
  simp only [S_coeff, holePrefixIneq, phpHoleIneq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, one_mul, finsupp_sum_apply_pt, sum_ite_le_single]
  by_cases hj : j = j'
  · subst hj
    have hs1 : (∑ r : Fin (k + 1), (Finsupp.single (⟨r.val, by omega⟩, j) (-1 : ℤ)) (i, j)) =
        if i.val ≤ k then -1 else 0 := by
      by_cases hi : i.val ≤ k
      · rw [ite_eq_left hi, Finset.sum_eq_single ⟨i.val, by omega⟩ (fun r _ hri ↦ by
          rw [single_pair_eq]; exact ite_eq_right (fun hp ↦
            hri (Fin.ext (congrArg (Fin.val (n := n + 1)) hp.1))))
          (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]; simp
      · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [single_pair_eq]
        exact ite_eq_right (fun hp ↦ by
          have hr := r.isLt; have hv : r.val = i.val := congrArg (Fin.val (n := n + 1)) hp.1
          omega)
    have hs2 : (∑ _r : Fin (k + 1), (Finsupp.single (p_next, j) (-1 : ℤ)) (i, j)) =
        if i.val = k + 1 then -((k + 1 : ℕ) : ℤ) else 0 := by
      by_cases hi : i.val = k + 1
      · rw [ite_eq_left hi, (Fin.ext hi.symm : p_next = i)]; simp [Finset.sum_const]
      · rw [ite_eq_right hi]; refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [single_pair_eq]
        exact ite_eq_right (fun hp ↦ hi (congrArg Fin.val hp.1.symm))
    rw [Finset.sum_add_distrib, hs1, hs2]
    by_cases h1 : i.val ≤ k
    · have h2 : i.val ≠ k + 1 := by omega
      rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨rfl, by omega⟩]
      push_cast; ring
    · by_cases h2 : i.val = k + 1
      · rw [ite_eq_right (fun h : j = j ∧ i.val ≤ k ↦ h1 h.2), ite_eq_right h1, ite_eq_left h2,
          ite_eq_left ⟨rfl, by omega⟩]
        push_cast; ring
      · rw [ite_eq_right (fun h : j = j ∧ i.val ≤ k ↦ h1 h.2), ite_eq_right h1, ite_eq_right h2,
          ite_eq_right (fun h : j = j ∧ i.val ≤ k + 1 ↦ by have := h.2; omega)]
        ring
  · rw [ite_eq_right (fun h : j = j' ∧ i.val ≤ k ↦ hj h.1),
      ite_eq_right (fun h : j = j' ∧ i.val ≤ k + 1 ↦ hj h.1), mul_zero, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [single_pair_eq, single_pair_eq, ite_eq_right (fun hp ↦ hj hp.2),
      ite_eq_right (fun hp ↦ hj hp.2), add_zero]

private lemma deriveHolePrefix (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    ∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hkn : k ≤ n) (π : CPProof (phpCP n)),
      ∃ π' : CPProof (phpCP n), π'.Proves (holePrefixIneq n k j) ∧
        (∀ J, π.Proves J → π'.Proves J) ∧ π'.size ≤ π.size + 2 * k ^ 2
  | 0, hk1, _, _ => False.elim (by omega)
  | 1, _, _, π => by
    obtain ⟨π', h', hext, hsize⟩ := cpAppend π (phpHoleIneq n ⟨0, by omega⟩ ⟨1, by omega⟩ j)
      (Or.inl (phpHoleIneq_mem_phpCP (Fin.mk_lt_mk.mpr Nat.zero_lt_one) j))
    have h01 : holePrefixIneq n 1 j = phpHoleIneq n ⟨0, by omega⟩ ⟨1, by omega⟩ j := by
      ext ⟨i, j'⟩
      · simp only [holePrefixIneq, phpHoleIneq, finsupp_sum_apply_pt, Finsupp.coe_add, Pi.add_apply,
          sum_ite_le_single, single_pair_eq]
        by_cases hj : j = j'
        · subst hj; rcases eq_or_ne i.val 0 with h0 | h0
          · simp [(Fin.ext h0 : i = ⟨0, by omega⟩)]
          · rcases eq_or_ne i.val 1 with h1 | h1
            · simp [(Fin.ext h1 : i = ⟨1, by omega⟩)]
            · rw [ite_eq_right (fun h : j = j ∧ i.val ≤ 1 ↦ by have := h.2; omega),
                ite_eq_right (fun h ↦ h0 (congrArg Fin.val h.1.symm)),
                ite_eq_right (fun h ↦ h1 (congrArg Fin.val h.1.symm)), add_zero]
        · simp [hj]
      · rfl
    exact ⟨π', h01 ▸ h', hext, by omega⟩
  | k + 2, _, hkn, π => by
    obtain ⟨π₁, h_prev, hext₁, hsize₁⟩ := deriveHolePrefix n hn j (k + 1) (by omega) (by omega) π
    let f : Fin (k + 2) → LinIneq (Fin (n + 1) × Fin n) :=
      fun r ↦ phpHoleIneq n ⟨r.val, by omega⟩ ⟨k + 2, by omega⟩ j
    obtain ⟨π₂, h_sum, hext₂, hsize₂⟩ := cpPushAxiomSum π₁ f
      (fun r ↦ phpHoleIneq_mem_phpCP (Fin.mk_lt_mk.mpr r.isLt) j)
    obtain ⟨π₃, h_comb, hext₃, hsize₃⟩ := cpAppend_comb π₂ (hext₂ _ h_prev) h_sum
      ((k + 1 : ℕ) : ℤ) 1 (Int.natCast_nonneg _) zero_le_one
    set M := ((k + 1 : ℕ) : ℤ) • holePrefixIneq n (k + 1) j +
      (1 : ℤ) • ⟨∑ r : Fin (k + 2), (f r).coeff, ∑ r : Fin (k + 2), (f r).rhs⟩
    have hM_coeff : M.coeff = ((k + 2 : ℕ) : ℤ) • (holePrefixIneq n (k + 2) j).coeff :=
      holePrefixIneq_step_coeff (n := n) (k := k + 1) (by omega) j
    obtain ⟨i_comb, hi_comb, heq_comb⟩ := List.mem_iff_getElem.mp h_comb
    obtain ⟨π₄, h_div, hext₄, hsize₄⟩ := cpAppend π₃ (M.divCeil ((k + 2 : ℕ) : ℤ))
      (Or.inr (Or.inr ⟨i_comb, hi_comb, ((k + 2 : ℕ) : ℤ), by omega,
        fun x ↦ heq_comb.symm ▸ (by rw [hM_coeff]; exact dvd_mul_right _ _), by rw [heq_comb]⟩))
    have hfinal : M.divCeil ((k + 2 : ℕ) : ℤ) = holePrefixIneq n (k + 2) j := by
      ext x
      · rw [LinIneq.coeff_divCeil, hM_coeff, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Int.mul_ediv_cancel_left _ (by omega)]
      · have hrhs : M.rhs = -(2 * ((k + 1 : ℕ) : ℤ) + 1) := by
          simp only [M, f, LinIneq.rhs_add, LinIneq.rhs_smul, one_mul, holePrefixIneq,
            phpHoleIneq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; push_cast; ring
        have hnum : -(2 * ((k + 1 : ℕ) : ℤ) + 1) + ((k + 2 : ℕ) : ℤ) - 1 =
            ((k + 2 : ℕ) : ℤ) * (-1) := by push_cast; ring
        rw [LinIneq.rhs_divCeil, hrhs, hnum, Int.mul_ediv_cancel_left (-1) (by omega)]; rfl
    have hsq : 2 * (k + 1) ^ 2 + (2 * (k + 1) + 1) + 1 + 1 ≤ 2 * (k + 2) ^ 2 := by nlinarith
    exact ⟨π₄, hfinal ▸ h_div, fun J hJ ↦ hext₄ J (hext₃ J (hext₂ J (hext₁ J hJ))), by omega⟩

private lemma deriveAllHoles (n : ℕ) (hn : 1 ≤ n) :
    ∀ (m : ℕ) (_hm : m ≤ n) (π : CPProof (phpCP n)),
      ∃ π' : CPProof (phpCP n), (∀ j : Fin n, j.val < m → π'.Proves (holePrefixIneq n n j)) ∧
        (∀ J, π.Proves J → π'.Proves J) ∧ π'.size ≤ π.size + m * (2 * n ^ 2)
  | 0, _, π => ⟨π, fun _ hj ↦ False.elim (by omega), fun _ h ↦ h, by omega⟩
  | m + 1, hm, π => by
    obtain ⟨π₁, hd₁, hext₁, hsize₁⟩ := deriveAllHoles n hn m (by omega) π
    obtain ⟨π₂, h_cur, hext₂, hsize₂⟩ := deriveHolePrefix n hn ⟨m, by omega⟩ n hn (le_refl n) π₁
    have hmul : m * (2 * n ^ 2) + 2 * n ^ 2 = (m + 1) * (2 * n ^ 2) := by ring
    refine ⟨π₂, fun j hj ↦ ?_, fun J hJ ↦ hext₂ J (hext₁ J hJ), by omega⟩
    by_cases hjm : j.val < m; · exact hext₂ _ (hd₁ j hjm)
    · exact (Fin.ext (by change j.val = m; omega) : j = ⟨m, by omega⟩) ▸ h_cur

/-- Cook–Coullard–Turán polynomial-size Cutting Planes refutation of $\mathrm{PHP}_{n+1}^n$:
for every $n$, `phpCP n` admits a refutation of size at most $4(n + 1)^3 + 4$. -/
theorem exists_cpRefutation_php (n : ℕ) :
    ∃ π : CPProof (phpCP n), π.IsRefutation ∧ π.size ≤ 4 * (n + 1) ^ 3 + 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (phpPigeonIneq 0 (0 : Fin 1) : LinIneq (Fin 1 × Fin 0)) = LinIneq.zeroLeOne := by
      ext ⟨i, j⟩ <;> [exact Fin.elim0 j; rfl]
    refine ⟨⟨[LinIneq.zeroLeOne], fun k hk ↦ ?_⟩, List.mem_singleton_self _, by simp [CPProof.size]⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact Or.inl (h0 ▸ phpPigeonIneq_mem_phpCP 0 0)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let π₀ : CPProof (phpCP (m + 1)) := ⟨[], fun k hk ↦ by simp at hk⟩
    have hπ₀ : π₀.size = 0 := rfl
    obtain ⟨π₁, hdH, _, hsize₁⟩ := deriveAllHoles (m + 1) hn (m + 1) (le_refl (m + 1)) π₀
    obtain ⟨π₂, hH, _, hsize₂⟩ := cpSumPrefix π₁
      (fun j : Fin (m + 1) ↦ holePrefixIneq (m + 1) (m + 1) j) (fun j ↦ hdH j j.isLt)
      m (Nat.lt_succ_self m)
    obtain ⟨π₃, hP, hext₃, hsize₃⟩ := cpPushAxiomSum π₂
      (fun i : Fin (m + 2) ↦ phpPigeonIneq (m + 1) i) (fun i ↦ phpPigeonIneq_mem_phpCP (m + 1) i)
    obtain ⟨π₄, hFinal, _, hsize₄⟩ := cpAppend_comb π₃ (hext₃ _ hH) hP 1 1 zero_le_one zero_le_one
    have hzero : (1 : ℤ) • ⟨∑ j : Fin (m + 1), (holePrefixIneq (m + 1) (m + 1) j).coeff,
          ∑ j : Fin (m + 1), (holePrefixIneq (m + 1) (m + 1) j).rhs⟩ +
        (1 : ℤ) • ⟨∑ i : Fin (m + 2), (phpPigeonIneq (m + 1) i).coeff,
          ∑ i : Fin (m + 2), (phpPigeonIneq (m + 1) i).rhs⟩ = LinIneq.zeroLeOne := by
      ext ⟨i, j⟩
      · simp only [LinIneq.coeff_add, LinIneq.coeff_smul, one_smul, holePrefixIneq, phpPigeonIneq,
          Finsupp.coe_add, Pi.add_apply, finsupp_sum_apply_pt, LinIneq.coeff_zeroLeOne,
          Finsupp.coe_zero, Pi.zero_apply]
        have hall : ∀ x : Fin (m + 2), x.val ≤ m + 1 := fun x ↦ Nat.le_of_lt_succ x.isLt
        simp only [hall, ↓reduceIte]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun y _ ↦ ?_; rw [← Finsupp.add_apply, ← Finsupp.single_add]; simp
      · simp only [LinIneq.rhs_add, LinIneq.rhs_smul, one_mul, holePrefixIneq, phpPigeonIneq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, LinIneq.rhs_zeroLeOne]; ring
    refine ⟨π₄, (CPProof.isRefutation_def π₄).mpr (hzero ▸ hFinal), ?_⟩
    have hlin : π₄.size ≤ (m + 1) * (2 * (m + 1) ^ 2) + m + (2 * (m + 1) + 1) + 1 := by omega
    have hpoly : (m + 1) * (2 * (m + 1) ^ 2) + m + (2 * (m + 1) + 1) + 1 ≤
        4 * (m + 1 + 1) ^ 3 + 4 := by nlinarith
    exact hlin.trans hpoly

/-- Semantic unsatisfiability of the Cutting Planes pigeonhole formula `phpCP n`. -/
theorem phpCP_unsatisfiable (n : ℕ) : IsUnsatisfiable (phpCP n) := by
  obtain ⟨π, href, _⟩ := exists_cpRefutation_php n; exact href.unsatisfiable

end CookCoullardTuran
end PigeonholeCP
end CuttingPlanes

/-! ### 3. Polynomial Calculus (`PC`) and Nullstellensatz Simulation -/

namespace PolynomialCalculus

section PCProof

/-- Sequential Polynomial Calculus (`PC`) derivation from a finite set `F` of multivariate
polynomials over a commutative ring `R`. Each line is either an axiom in `F`, a Boolean axiom
$X_x^2 - X_x$, an $R$-linear combination $\alpha \cdot f + \beta \cdot g$ of two earlier lines, or
a variable product $X_v \cdot f$ of an earlier line. -/
structure PCProof (R : Type*) [CommRing R] {σ : Type*} (F : Finset (MvPolynomial σ R)) where
  /-- Sequence of derived polynomials. -/
  lines : List (MvPolynomial σ R)
  /-- Justification of each derivation step. -/
  valid : ∀ (k : ℕ) (hk : k < lines.length),
    lines[k] ∈ F ∨
    (∃ x : σ, lines[k] = booleanAxiom x) ∨
    (∃ (i j : ℕ) (hik : i < k) (hjk : j < k) (α β : R),
      lines[k] = α • (lines[i]'(lt_trans hik hk)) + β • (lines[j]'(lt_trans hjk hk))) ∨
    (∃ (i : ℕ) (hik : i < k) (v : σ),
      lines[k] = MvPolynomial.X v * (lines[i]'(lt_trans hik hk)))

namespace PCProof

variable {R : Type*} [CommRing R] {σ : Type*} {F : Finset (MvPolynomial σ R)}

/-- Number of lines in a Polynomial Calculus proof. -/
@[expose] def size (π : PCProof R F) : ℕ := π.lines.length

theorem size_def (π : PCProof R F) : π.size = π.lines.length := rfl

/-- Maximum total degree across all polynomials derived in `π` (`0` if empty). -/
@[expose] noncomputable def degree (π : PCProof R F) : ℕ :=
  π.lines.foldr (fun f d ↦ max f.totalDegree d) 0

theorem degree_def (π : PCProof R F) :
    π.degree = π.lines.foldr (fun f d ↦ max f.totalDegree d) 0 := rfl

private lemma degree_foldr_le {l : List (MvPolynomial σ R)} {f : MvPolynomial σ R} (hf : f ∈ l) :
    f.totalDegree ≤ l.foldr (fun g d ↦ max g.totalDegree d) 0 := by
  induction l with
  | nil => simp at hf
  | cons g rest ih =>
    rcases List.mem_cons.mp hf with rfl | hrest <;>
      [exact le_max_left _ _; exact le_trans (ih hrest) (le_max_right _ _)]

private lemma degree_foldr_le_iff {l : List (MvPolynomial σ R)} {d : ℕ} :
    l.foldr (fun g m ↦ max g.totalDegree m) 0 ≤ d ↔ ∀ f ∈ l, f.totalDegree ≤ d := by
  induction l with
  | nil => simp
  | cons g rest ih => simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

@[simp, grind =] theorem degree_le_iff {π : PCProof R F} {d : ℕ} :
    π.degree ≤ d ↔ ∀ f ∈ π.lines, f.totalDegree ≤ d := degree_foldr_le_iff

/-- Every polynomial appearing in `π` has total degree at most `π.degree`. -/
theorem totalDegree_le_of_mem {π : PCProof R F} {f : MvPolynomial σ R} (hf : f ∈ π.lines) :
    f.totalDegree ≤ π.degree := degree_foldr_le hf

/-- Predicate asserting that `π` derives polynomial `f`. -/
@[expose] def Proves (π : PCProof R F) (f : MvPolynomial σ R) : Prop := f ∈ π.lines

theorem proves_def (π : PCProof R F) (f : MvPolynomial σ R) :
    π.Proves f ↔ f ∈ π.lines := Iff.rfl

/-- Predicate asserting that `π` is a Polynomial Calculus refutation (deriving `1`). -/
@[expose] def IsRefutation (π : PCProof R F) : Prop := (1 : MvPolynomial σ R) ∈ π.lines

theorem isRefutation_def (π : PCProof R F) :
    π.IsRefutation ↔ (1 : MvPolynomial σ R) ∈ π.lines := Iff.rfl

/-- Semantic soundness of Polynomial Calculus derivations: any assignment `a : σ → R` vanishing on
`F` and satisfying `a x ^ 2 - a x = 0` for all `x` vanishes on every derived line in `π`. -/
theorem sound (π : PCProof R F) (a : σ → R) (hF : IsSolution F a)
    (hbool : ∀ x : σ, a x ^ 2 - a x = 0) :
    ∀ f ∈ π.lines, MvPolynomial.eval a f = 0 := by
  have hidx : ∀ (k : ℕ) (hk : k < π.lines.length), MvPolynomial.eval a (π.lines[k]) = 0 := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases π.valid k hk with hmem | ⟨x, heq⟩ | ⟨i, j, hik, hjk, α, β, heq⟩ | ⟨i, hik, v, heq⟩
      · exact hF _ hmem
      · rw [heq, eval_booleanAxiom]; exact hbool x
      · rw [heq, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          ih i hik (lt_trans hik hk), mul_zero, zero_add, MvPolynomial.smul_eq_C_mul,
          map_mul, MvPolynomial.eval_C, ih j hjk (lt_trans hjk hk), mul_zero]
      · rw [heq, map_mul, ih i hik (lt_trans hik hk), mul_zero]
  intro f hf; rcases List.mem_iff_getElem.mp hf with ⟨k, hk, rfl⟩; exact hidx k hk

/-- Semantic soundness of Polynomial Calculus derivations on `{0, 1}`-valued assignments. -/
theorem sound_of_boolean (π : PCProof R F) (a : σ → R) (hF : IsSolution F a)
    (hbool : ∀ x : σ, a x = 0 ∨ a x = 1) : ∀ f ∈ π.lines, MvPolynomial.eval a f = 0 :=
  π.sound a hF fun x ↦ by rcases hbool x with hx | hx <;> simp [hx]

/-- Semantic soundness of Polynomial Calculus derivations when `F` contains all Boolean axioms. -/
theorem sound_of_hasBooleanAxioms (π : PCProof R F) (hBool : HasBooleanAxioms F)
    (a : σ → R) (hF : IsSolution F a) : ∀ f ∈ π.lines, MvPolynomial.eval a f = 0 :=
  π.sound a hF fun x ↦ by simpa using hF (booleanAxiom x) (hBool x)

/-- Soundness of Polynomial Calculus refutations when `F` contains the Boolean axioms: over a
nontrivial commutative ring, `F` is unsolvable. -/
theorem IsRefutation.isUnsolvable [Nontrivial R] (hBool : HasBooleanAxioms F)
    {π : PCProof R F} (href : π.IsRefutation) : IsUnsolvable F := fun ⟨a, ha⟩ ↦ by
  simpa using π.sound_of_hasBooleanAxioms hBool a ha 1 href

/-- Soundness of Polynomial Calculus refutations against `{0, 1}`-valued assignments: over a
nontrivial commutative ring, no Boolean assignment satisfies `F`. -/
theorem IsRefutation.not_exists_boolean_solution [Nontrivial R]
    {π : PCProof R F} (href : π.IsRefutation) :
    ¬ ∃ a : σ → R, IsSolution F a ∧ ∀ x : σ, a x = 0 ∨ a x = 1 :=
  fun ⟨a, ha, hbool⟩ ↦ by simpa using π.sound_of_boolean a ha hbool 1 href

/-- Over a nontrivial commutative ring with finitely many variables, any system admitting a
Polynomial Calculus refutation is unsolvable upon adjoining all Boolean axioms. -/
theorem IsRefutation.isUnsolvable_union_booleanAxioms [Nontrivial R]
    [Fintype σ] [DecidableEq (MvPolynomial σ R)] {π : PCProof R F} (href : π.IsRefutation) :
    IsUnsolvable (F ∪ Finset.univ.image booleanAxiom) := by
  rintro ⟨a, ha⟩
  have hbool : ∀ x : σ, a x ^ 2 - a x = 0 := fun x ↦ by
    simpa using ha (booleanAxiom x)
      (Finset.mem_union_right F (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  simpa using π.sound a (ha.mono Finset.subset_union_left) hbool 1 href

end PCProof
end PCProof

section Simulation

private lemma pcAppend {R : Type*} [CommRing R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (π : PCProof R F) (d : ℕ) (hπ : π.degree ≤ d)
    (g : MvPolynomial σ R) (hg_deg : g.totalDegree ≤ d)
    (hg : g ∈ F ∨
      (∃ (i j : ℕ) (_ : i < π.lines.length) (_ : j < π.lines.length) (α β : R),
        g = α • π.lines[i] + β • π.lines[j]) ∨
      (∃ (i : ℕ) (_ : i < π.lines.length) (v : σ), g = MvPolynomial.X v * π.lines[i])) :
    ∃ π' : PCProof R F, π'.Proves g ∧ (∀ p, π.Proves p → π'.Proves p) ∧ π'.degree ≤ d := by
  refine ⟨⟨π.lines ++ [g], fun k hk ↦ ?_⟩, List.mem_append_right _ (List.mem_singleton_self _),
    fun p hp ↦ List.mem_append_left [g] hp, ?_⟩
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hk_lt : k < π.lines.length
    · rw [List.getElem_append_left hk_lt]
      rcases π.valid k hk_lt with hm | ⟨x, heq⟩ | ⟨i, j, hi, hj, α, β, heq⟩ | ⟨i, hi, v, heq⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl ⟨x, heq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, j, hi, hj, α, β, by
          rw [List.getElem_append_left (lt_trans hi hk_lt),
            List.getElem_append_left (lt_trans hj hk_lt)]; exact heq⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, v,
          by rw [List.getElem_append_left (lt_trans hi hk_lt)]; exact heq⟩))
    · have hkeq : k = π.lines.length := by omega
      subst hkeq; simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_singleton]
      rcases hg with hm | ⟨i, j, hi, hj, α, β, heq⟩ | ⟨i, hi, v, heq⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inl ⟨i, j, hi, hj, α, β,
          by rw [List.getElem_append_left hi, List.getElem_append_left hj]; exact heq⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, v, by rw [List.getElem_append_left hi]; exact heq⟩))
  · rw [PCProof.degree_le_iff]; intro p hp; rcases List.mem_append.mp hp with hp_old | hp_new
    · exact PCProof.degree_le_iff.mp hπ p hp_old
    · rw [List.mem_singleton.mp hp_new]; exact hg_deg

private lemma pcAppend_comb {R : Type*} [CommRing R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (π : PCProof R F) (d : ℕ) (hπ : π.degree ≤ d)
    {g₁ g₂ : MvPolynomial σ R} (h₁ : π.Proves g₁) (h₂ : π.Proves g₂) (α β : R) :
    ∃ π' : PCProof R F,
      π'.Proves (α • g₁ + β • g₂) ∧ (∀ p, π.Proves p → π'.Proves p) ∧ π'.degree ≤ d := by
  have hdeg : (α • g₁ + β • g₂).totalDegree ≤ d := (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_smul_le α g₁).trans (PCProof.degree_le_iff.mp hπ g₁ h₁))
      ((MvPolynomial.totalDegree_smul_le β g₂).trans (PCProof.degree_le_iff.mp hπ g₂ h₂)))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  exact pcAppend π d hπ _ hdeg (Or.inr (Or.inl ⟨i, j, hi, hj, α, β, rfl⟩))

private lemma single_add_sub_single_one {σ : Type*} {m : σ →₀ ℕ} {x : σ} (hx : 0 < m x) :
    Finsupp.single x 1 + (m - Finsupp.single x 1) = m := by
  ext y; classical
  rcases eq_or_ne y x with rfl | hne
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne]; omega

private lemma pcDeriveMonomialOneMul {R : Type*} [CommRing R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (d : ℕ) (f : MvPolynomial σ R) :
    ∀ (k : ℕ) (m : σ →₀ ℕ), (m.sum fun _ e ↦ e) = k → k + f.totalDegree ≤ d →
      ∀ (π : PCProof R F), π.degree ≤ d → π.Proves f →
        ∃ π' : PCProof R F, π'.Proves (MvPolynomial.monomial m 1 * f) ∧
          (∀ p, π.Proves p → π'.Proves p) ∧ π'.degree ≤ d
  | 0, m, hm, _, π, hπ, hf => by
    have hm0 : m = 0 := by
      ext x; by_contra hne
      have hle : m x ≤ m.sum fun _ e ↦ e := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hne)
      have hpos : 0 < m x := Nat.pos_of_ne_zero hne; omega
    subst hm0; rw [MvPolynomial.monomial_zero', map_one, one_mul]; exact ⟨π, hf, fun _ h ↦ h, hπ⟩
  | k + 1, m, hm, hdeg, π, hπ, hf => by
    have hsupp : m.support.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (m.sum fun _ e ↦ e) = 0 := by simp [Finsupp.sum, hemp]
      omega
    obtain ⟨v, hv⟩ := hsupp
    have hv_pos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    set m' : σ →₀ ℕ := m - Finsupp.single v 1
    have hm'_sum : (m'.sum fun _ e ↦ e) = k := by
      have hs := congrArg (fun n : σ →₀ ℕ ↦ n.sum fun _ e ↦ e) (single_add_sub_single_one hv_pos)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl] at hs
      change 1 + (m'.sum fun _ e ↦ e) = m.sum fun _ e ↦ e at hs; omega
    obtain ⟨π₁, hp₁, hext₁, hπ₁⟩ := pcDeriveMonomialOneMul d f k m' hm'_sum (by omega) π hπ hf
    have hmul_eq : MvPolynomial.X v * (MvPolynomial.monomial m' (1 : R) * f) =
        MvPolynomial.monomial m 1 * f := by
      rw [← mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        single_add_sub_single_one hv_pos]
    have hdeg_new : (MvPolynomial.monomial m (1 : R) * f).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_mul _ _).trans
        ((add_le_add (MvPolynomial.totalDegree_monomial_le m 1) le_rfl).trans
          (by change (m.sum fun _ e ↦ e) + f.totalDegree ≤ d; omega))
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp₁
    obtain ⟨π₂, hp₂, hext₂, hπ₂⟩ := pcAppend π₁ d hπ₁ (MvPolynomial.monomial m 1 * f) hdeg_new
      (Or.inr (Or.inr ⟨i, hi, v, by rw [heq, hmul_eq]⟩))
    exact ⟨π₂, hp₂, fun p hp ↦ hext₂ p (hext₁ p hp), hπ₂⟩

private lemma pcDeriveMonomialMul {R : Type*} [CommRing R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (d : ℕ) (f : MvPolynomial σ R)
    (m : σ →₀ ℕ) (c : R) (hm_deg : (m.sum fun _ e ↦ e) + f.totalDegree ≤ d)
    (π : PCProof R F) (hπ : π.degree ≤ d) (hf : π.Proves f) :
    ∃ π' : PCProof R F, π'.Proves (MvPolynomial.monomial m c * f) ∧
      (∀ p, π.Proves p → π'.Proves p) ∧ π'.degree ≤ d := by
  obtain ⟨π₁, hp₁, hext₁, hπ₁⟩ :=
    pcDeriveMonomialOneMul d f (m.sum fun _ e ↦ e) m rfl hm_deg π hπ hf
  obtain ⟨π₂, hp₂, hext₂, hπ₂⟩ := pcAppend_comb π₁ d hπ₁ hp₁ hp₁ c 0
  have hfinal : c • (MvPolynomial.monomial m (1 : R) * f) +
      (0 : R) • (MvPolynomial.monomial m (1 : R) * f) = MvPolynomial.monomial m c * f := by
    rw [zero_smul, add_zero, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
      MvPolynomial.C_mul_monomial, mul_one]
  exact ⟨π₂, hfinal ▸ hp₂, fun p hp ↦ hext₂ p (hext₁ p hp), hπ₂⟩

private lemma pcDeriveSum {R : Type*} [CommRing R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (d : ℕ) :
    ∀ (l : List (MvPolynomial σ R)), l ≠ [] → ∀ (π : PCProof R F), π.degree ≤ d →
      (∀ g ∈ l, ∀ (π₀ : PCProof R F), π₀.degree ≤ d →
        ∃ π₁ : PCProof R F, π₁.Proves g ∧ (∀ p, π₀.Proves p → π₁.Proves p) ∧ π₁.degree ≤ d) →
      ∃ π' : PCProof R F, π'.Proves l.sum ∧ (∀ p, π.Proves p → π'.Proves p) ∧ π'.degree ≤ d
  | [], hl, _, _, _ => False.elim (hl rfl)
  | [a], _, π, hπ, hderive => by simpa using hderive a List.mem_cons_self π hπ
  | a :: b :: rest, _, π, hπ, hderive => by
    obtain ⟨π₁, ha, hext₁, hπ₁⟩ := hderive a List.mem_cons_self π hπ
    obtain ⟨π₂, hrest, hext₂, hπ₂⟩ := pcDeriveSum d (b :: rest) (by simp) π₁ hπ₁
      (fun g hg ↦ hderive g (List.mem_cons_of_mem _ hg))
    obtain ⟨π₃, hsum, hext₃, hπ₃⟩ := pcAppend_comb π₂ d hπ₂ (hext₂ _ ha) hrest 1 1
    exact ⟨π₃, (by simp : (1 : R) • a + (1 : R) • (b :: rest).sum = (a :: b :: rest).sum) ▸ hsum,
      fun p hp ↦ hext₃ p (hext₂ p (hext₁ p hp)), hπ₃⟩

private lemma exists_pcRefutation_of_nsRefutation {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} {F : Finset (MvPolynomial σ R)} (L : NSRefutation F) :
    ∃ π : PCProof R F, π.IsRefutation ∧ π.degree ≤ L.degree := by
  classical
  let fPos : Finset (MvPolynomial σ R) := F.filter (fun f ↦ L.coeff f * f ≠ 0)
  have hsum_fPos : ∑ f ∈ fPos, L.coeff f * f = 1 := by
    rw [← L.sum_eq_one]; exact Finset.sum_filter_ne_zero F
  have hfPos_ne : fPos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_fPos; exact zero_ne_one hsum_fPos
  let l := fPos.toList.map (fun f ↦ L.coeff f * f)
  have hl_ne : l ≠ [] := by
    intro hemp; obtain ⟨f, hf⟩ := hfPos_ne
    have hmem : L.coeff f * f ∈ l := List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, rfl⟩
    rw [hemp] at hmem; simp at hmem
  have hderive : ∀ g ∈ l, ∀ (π₀ : PCProof R F), π₀.degree ≤ L.degree → ∃ π₁ : PCProof R F,
      π₁.Proves g ∧ (∀ p, π₀.Proves p → π₁.Proves p) ∧ π₁.degree ≤ L.degree := by
    intro g hg π₀ hπ₀; rcases List.mem_map.mp hg with ⟨f, hf_list, rfl⟩
    rcases Finset.mem_filter.mp (Finset.mem_toList.mp hf_list) with ⟨hf_F, hne⟩
    have hcf_ne : L.coeff f ≠ 0 := left_ne_zero_of_mul hne
    have hmul_deg : (L.coeff f).totalDegree + f.totalDegree ≤ L.degree := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hcf_ne (right_ne_zero_of_mul hne)]
      exact L.totalDegree_coeff_mul_le hf_F
    let lm := (L.coeff f).support.toList.map
      (fun m ↦ MvPolynomial.monomial m ((L.coeff f).coeff m) * f)
    have hlm_ne : lm ≠ [] := by
      intro hemp; apply hcf_ne; rw [← MvPolynomial.support_eq_empty]
      ext m; simp only [Finset.notMem_empty, iff_false]; intro hm
      have hmem : MvPolynomial.monomial m ((L.coeff f).coeff m) * f ∈ lm :=
        List.mem_map.mpr ⟨m, Finset.mem_toList.mpr hm, rfl⟩
      rw [hemp] at hmem; simp at hmem
    have hderive_m : ∀ u ∈ lm, ∀ (π₁ : PCProof R F), π₁.degree ≤ L.degree → ∃ π₂ : PCProof R F,
        π₂.Proves u ∧ (∀ p, π₁.Proves p → π₂.Proves p) ∧ π₂.degree ≤ L.degree := by
      intro u hu π₁ hπ₁; rcases List.mem_map.mp hu with ⟨m, hm_list, rfl⟩
      have hm_deg : (m.sum fun _ e ↦ e) + f.totalDegree ≤ L.degree :=
        (add_le_add (MvPolynomial.le_totalDegree (Finset.mem_toList.mp hm_list)) le_rfl).trans
          hmul_deg
      obtain ⟨πa, hfa, hexta, hπa⟩ :=
        pcAppend π₁ L.degree hπ₁ f (Nat.le_trans (Nat.le_add_left _ _) hmul_deg) (Or.inl hf_F)
      obtain ⟨πb, hmb, hextb, hπb⟩ :=
        pcDeriveMonomialMul L.degree f m ((L.coeff f).coeff m) hm_deg πa hπa hfa
      exact ⟨πb, hmb, fun p hp ↦ hextb p (hexta p hp), hπb⟩
    obtain ⟨π₁, hsum_m, hext₁, hπ₁⟩ := pcDeriveSum L.degree lm hlm_ne π₀ hπ₀ hderive_m
    have hsum_eq : lm.sum = L.coeff f * f := by
      rw [Finset.sum_map_toList (L.coeff f).support
        (fun m ↦ MvPolynomial.monomial m ((L.coeff f).coeff m) * f),
        ← Finset.sum_mul, ← (L.coeff f).as_sum]
    exact ⟨π₁, hsum_eq ▸ hsum_m, hext₁, hπ₁⟩
  let π₀ : PCProof R F := ⟨[], fun k hk ↦ by simp at hk⟩
  obtain ⟨π, hsum, _, hdeg⟩ :=
    pcDeriveSum L.degree l hl_ne π₀ (by simp [PCProof.degree, π₀]) hderive
  have h1 : l.sum = 1 := by
    rw [Finset.sum_map_toList fPos (fun f ↦ L.coeff f * f)]; exact hsum_fPos
  exact ⟨π, (PCProof.isRefutation_def π).mpr (h1 ▸ hsum), hdeg⟩

end Simulation
end PolynomialCalculus

section NSRefutationSimulation

open PolynomialCalculus

/-- Degree-preserving simulation of Nullstellensatz refutations in Polynomial Calculus over an
integral domain: `L : NSRefutation F` yields `L.toPCProof` of degree at most `max L.degree 2`. -/
noncomputable def NSRefutation.toPCProof {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (L : NSRefutation F) : PCProof R F :=
  Classical.choose (exists_pcRefutation_of_nsRefutation L)

/-- `L.toPCProof` is a valid Polynomial Calculus refutation of `F`. -/
theorem NSRefutation.toPCProof_isRefutation {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (L : NSRefutation F) : L.toPCProof.IsRefutation :=
  (Classical.choose_spec (exists_pcRefutation_of_nsRefutation L)).1

/-- The Polynomial Calculus refutation `L.toPCProof` has degree at most `max L.degree 2`. -/
theorem NSRefutation.degree_toPCProof_le {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {F : Finset (MvPolynomial σ R)} (L : NSRefutation F) :
    L.toPCProof.degree ≤ max L.degree 2 :=
  (Classical.choose_spec (exists_pcRefutation_of_nsRefutation L)).2.trans (le_max_left _ _)

end NSRefutationSimulation

namespace PolynomialCalculus

section Witness

private lemma totalDegree_X_le_one_pc {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

/-- Unconditional non-degenerate Polynomial Calculus refutation witness over `ℚ`:
`F = {1 - X 0, X 0 * (1 - X 1), X 1}` excludes `1`, is unsolvable, and has a degree-`≤ 2` proof. -/
theorem exists_pcRefutation_witness :
    ∃ (F : Finset (MvPolynomial (Fin 2) ℚ)) (π : PCProof ℚ F),
      (1 : MvPolynomial (Fin 2) ℚ) ∉ F ∧ π.IsRefutation ∧ π.degree ≤ 2 ∧ IsUnsolvable F := by
  let x₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
  let f₁ : MvPolynomial (Fin 2) ℚ := 1 - x₀
  let f₂ : MvPolynomial (Fin 2) ℚ := x₀ * (1 - x₁)
  let f₃ : MvPolynomial (Fin 2) ℚ := x₁
  let F : Finset (MvPolynomial (Fin 2) ℚ) := {f₁, f₂, f₃}
  have hf₁ : f₁ ∈ F := Finset.mem_insert_self _ _
  have hf₂ : f₂ ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hf₃ : f₃ ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h1_not_mem : (1 : MvPolynomial (Fin 2) ℚ) ∉ F := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · have := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (2 : ℚ))) h
      simp [f₁, x₀] at this; norm_num at this
    · rcases Finset.mem_insert.mp h with h | h
      · have := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (2 : ℚ))) h
        simp [f₂, x₀, x₁] at this; norm_num at this
      · have := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (2 : ℚ))) (Finset.mem_singleton.mp h)
        simp [f₃, x₁] at this
  have hunsat : IsUnsolvable F := by
    rintro ⟨a, ha⟩
    have h1 : a 0 = 1 := by
      have := ha f₁ hf₁; simp [f₁, x₀, sub_eq_zero] at this; exact this.symm
    have h3 : a 1 = 0 := by simpa [f₃, x₁] using ha f₃ hf₃
    have h2 := ha f₂ hf₂; simp [f₂, x₀, x₁, h1, h3] at h2
  let lines : List (MvPolynomial (Fin 2) ℚ) := [f₁, f₂, f₃, x₀ * f₃, f₂ + x₀ * f₃, 1]
  have hvalid : ∀ (k : ℕ) (hk : k < lines.length),
      lines[k] ∈ F ∨ (∃ x : Fin 2, lines[k] = booleanAxiom x) ∨
      (∃ (i j : ℕ) (hik : i < k) (hjk : j < k) (α β : ℚ),
        lines[k] = α • (lines[i]'(lt_trans hik hk)) + β • (lines[j]'(lt_trans hjk hk))) ∨
      (∃ (i : ℕ) (hik : i < k) (v : Fin 2),
        lines[k] = MvPolynomial.X v * (lines[i]'(lt_trans hik hk))) := by
    intro k hk; have hk6 : k < 6 := by simpa [lines] using hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hf₁
    · exact Or.inl hf₂
    · exact Or.inl hf₃
    · exact Or.inr (Or.inr (Or.inr ⟨2, by omega, 0, rfl⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨1, 3, by omega, by omega, 1, 1, by simp [lines]⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨0, 4, by omega, by omega, 1, 1, by
        simp [lines, f₁, f₂, f₃, x₀, x₁]; ring⟩))
  let π : PCProof ℚ F := ⟨lines, hvalid⟩
  have hdeg : π.degree ≤ 2 := by
    rw [PCProof.degree_le_iff]; intro g hg
    have hx₀ : x₀.totalDegree ≤ 1 := totalDegree_X_le_one_pc 0
    have hx₁ : x₁.totalDegree ≤ 1 := totalDegree_X_le_one_pc 1
    simp only [π, lines, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hx₀.trans (by omega)))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hsub : (1 - x₁).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hx₁)
      omega
    · dsimp only [f₃]; omega
    · dsimp only [f₃]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · rw [(by simp [f₂, f₃, x₀, x₁]; ring : f₂ + x₀ * f₃ = x₀)]; omega
    · simp
  exact ⟨F, π, h1_not_mem, by simp [PCProof.IsRefutation, π, lines], hdeg, hunsat⟩

end Witness
end PolynomialCalculus
end ProofComplexity
