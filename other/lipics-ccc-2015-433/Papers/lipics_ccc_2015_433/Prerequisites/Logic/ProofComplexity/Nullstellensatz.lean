module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajicek, "Extended Nullstellensatz proof systems", arXiv:2301.10617, https://arxiv.org/abs/2301.10617.
   Original paper copyright (c) 2023 the author(s), licensed under CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Nullstellensatz Refutations, Degree-$d$ Designs, and Pseudo-Solutions

Hilbert's Nullstellensatz proof system, degree-$d$ designs, polynomial decision trees, and
Krajíček's pseudo-solutions over commutative rings and prime fields:

1. **Polynomial systems & partial evaluation** (`booleanAxiom`, `fieldAxiom`, `HasBooleanAxioms`,
   `IsSolution`, `IsSolvable`, `IsUnsolvable`, `evalRight`, `totalDegree_evalRight_le`).
2. **Nullstellensatz refutations & degree** (`NSRefutation`, `NSRefutation.degree`,
   `HasNSRefutation`, `NSRefutation.mono`, `NSRefutation.isUnsolvable`).
3. **Degree-$d$ designs & conflict pairs** (`Design`, `Design.eval`, `Design.ofAdditiveZMod`,
   `Design.ofSolution`, `Design.not_hasNSRefutation`, `Design.IsConflictPair`,
   `Design.exists_isConflictPair_of_isUnsolvable`).
4. **Polynomial decision trees & pseudo-solutions** (`PolyTree`, `PolyTree.HeightLE`,
   `PolyTree.height`, `PolyTree.eval`, `PolyTree.bind`, `PolyTree.binarySearchIndex`,
   `PolyTree.binarySearchList`, `IsPseudoSolution`).

## Main declarations

- `ProofComplexity.booleanAxiom`, `ProofComplexity.fieldAxiom`, `ProofComplexity.HasBooleanAxioms`,
  `ProofComplexity.IsSolution`, `ProofComplexity.IsSolvable`, `ProofComplexity.IsUnsolvable`,
  `ProofComplexity.IsSolution.eval_booleanAxiom_eq_zero_or_one`,
  `ProofComplexity.eval_fieldAxiom_eq_zero`, `ProofComplexity.evalRight`,
  `ProofComplexity.totalDegree_evalRight_le`.
- `ProofComplexity.NSRefutation`, `ProofComplexity.NSRefutation.degree`,
  `ProofComplexity.HasNSRefutation`, `ProofComplexity.NSRefutation.mono`,
  `ProofComplexity.NSRefutation.isUnsolvable`.
- `ProofComplexity.Design`, `ProofComplexity.Design.eval`, `ProofComplexity.Design.ofAdditiveZMod`,
  `ProofComplexity.Design.ofSolution`, `ProofComplexity.Design.not_hasNSRefutation`,
  `ProofComplexity.Design.IsConflictPair`,
  `ProofComplexity.Design.exists_isConflictPair_of_isUnsolvable`.
- `ProofComplexity.PolyTree`, `ProofComplexity.PolyTree.HeightLE`, `ProofComplexity.PolyTree.eval`,
  `ProofComplexity.PolyTree.height`, `ProofComplexity.PolyTree.bind`,
  `ProofComplexity.PolyTree.binarySearchIndex`, `ProofComplexity.PolyTree.binarySearchList`,
  `ProofComplexity.IsPseudoSolution`, `ProofComplexity.isPseudoSolution_singleton_ofSolution`,
  `ProofComplexity.isPseudoSolution_booleanAxiom_singleton`,
  `ProofComplexity.isEmpty_design_contradictoryLinear`,
  `ProofComplexity.isEmpty_design_contradictoryLinear_zmod2`.
-/

@[expose] public section

namespace ProofComplexity

section PolynomialSystems
section CommRing
variable {R : Type*} [CommRing R] {σ τ : Type*}

private lemma totalDegree_X_le_one (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

/-- The Boolean axiom polynomial $X_x^2 - X_x$ forcing variable $x$ into $\{0, 1\}$ over domains. -/
noncomputable def booleanAxiom (x : σ) : MvPolynomial σ R :=
  MvPolynomial.X x ^ 2 - MvPolynomial.X x

theorem booleanAxiom_def (x : σ) :
    booleanAxiom (R := R) x = MvPolynomial.X x ^ 2 - MvPolynomial.X x := rfl

@[simp, grind =]
theorem eval_booleanAxiom (a : σ → R) (x : σ) :
    MvPolynomial.eval a (booleanAxiom x) = a x ^ 2 - a x := by simp [booleanAxiom]

/-- The Boolean axiom $X_x^2 - X_x$ has total degree at most $2$ over any commutative ring. -/
theorem totalDegree_booleanAxiom_le (x : σ) :
    (booleanAxiom (R := R) x).totalDegree ≤ 2 := by
  have hX : (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := totalDegree_X_le_one x
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le ((MvPolynomial.totalDegree_pow _ _).trans (by omega)) (hX.trans (by omega)))

@[simp]
theorem totalDegree_booleanAxiom [Nontrivial R] (x : σ) :
    (booleanAxiom (R := R) x).totalDegree = 2 := by
  rw [booleanAxiom, sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt] <;> simp

/-- Predicate asserting that `F` contains `booleanAxiom x` for every variable `x : σ`. -/
def HasBooleanAxioms (F : Finset (MvPolynomial σ R)) : Prop := ∀ x : σ, booleanAxiom x ∈ F

@[simp, grind =]
theorem hasBooleanAxioms_iff {F : Finset (MvPolynomial σ R)} :
    HasBooleanAxioms F ↔ ∀ x : σ, booleanAxiom x ∈ F := Iff.rfl

/-- An assignment `a : σ → R` is a solution of `F` if every polynomial in `F` vanishes at `a`. -/
def IsSolution (F : Finset (MvPolynomial σ R)) (a : σ → R) : Prop :=
  ∀ f ∈ F, MvPolynomial.eval a f = 0

@[simp, grind =]
theorem isSolution_iff {F : Finset (MvPolynomial σ R)} {a : σ → R} :
    IsSolution F a ↔ ∀ f ∈ F, MvPolynomial.eval a f = 0 := Iff.rfl

theorem isSolution_empty (a : σ → R) : IsSolution (∅ : Finset (MvPolynomial σ R)) a := by
  simp [IsSolution]

theorem isSolution_singleton {f : MvPolynomial σ R} {a : σ → R} :
    IsSolution ({f} : Finset (MvPolynomial σ R)) a ↔ MvPolynomial.eval a f = 0 := by
  simp [IsSolution]

/-- Restriction of a solution of `G` along a subset `F ⊆ G`. -/
theorem IsSolution.mono {F G : Finset (MvPolynomial σ R)} {a : σ → R}
    (hFG : F ⊆ G) (ha : IsSolution G a) : IsSolution F a := fun f hf ↦ ha f (hFG hf)

/-- A finite polynomial system `F` is solvable over `R` if it admits a solution `a : σ → R`. -/
def IsSolvable (F : Finset (MvPolynomial σ R)) : Prop := ∃ a : σ → R, IsSolution F a

@[simp, grind =]
theorem isSolvable_iff {F : Finset (MvPolynomial σ R)} :
    IsSolvable F ↔ ∃ a : σ → R, IsSolution F a := Iff.rfl

/-- A finite polynomial system `F` is unsolvable over `R` if it has no solution `a : σ → R`. -/
def IsUnsolvable (F : Finset (MvPolynomial σ R)) : Prop := ¬ IsSolvable F

@[simp, grind =]
theorem isUnsolvable_iff {F : Finset (MvPolynomial σ R)} :
    IsUnsolvable F ↔ ¬ IsSolvable F := Iff.rfl

theorem isUnsolvable_iff_forall {F : Finset (MvPolynomial σ R)} :
    IsUnsolvable F ↔ ∀ a : σ → R, ∃ f ∈ F, MvPolynomial.eval a f ≠ 0 := by
  simp [IsUnsolvable, IsSolvable, IsSolution]

/-- Unsolvability is preserved under adding polynomials (`F ⊆ G`). -/
theorem IsUnsolvable.mono {F G : Finset (MvPolynomial σ R)}
    (hFG : F ⊆ G) (hF : IsUnsolvable F) : IsUnsolvable G := fun ⟨a, ha⟩ ↦ hF ⟨a, ha.mono hFG⟩

/-- Partial evaluation of right-hand variables `τ` in `MvPolynomial (σ ⊕ τ) R` by `b : τ → R`. -/
noncomputable def evalRight (b : τ → R) : MvPolynomial (σ ⊕ τ) R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ b))

theorem evalRight_def (b : τ → R) :
    evalRight (σ := σ) b = MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ b)) := rfl

@[simp, grind =]
theorem evalRight_X_inl (b : τ → R) (x : σ) :
    evalRight b (MvPolynomial.X (Sum.inl x)) = MvPolynomial.X x := by simp [evalRight]

@[simp, grind =]
theorem evalRight_X_inr (b : τ → R) (r : τ) :
    evalRight (σ := σ) b (MvPolynomial.X (Sum.inr r)) = MvPolynomial.C (b r) := by simp [evalRight]

/-- Partial evaluation of right-hand variables preserves constant polynomials. -/
@[grind =]
theorem evalRight_C (b : τ → R) (c : R) :
    evalRight (σ := σ) b (MvPolynomial.C c) = MvPolynomial.C c := by simp [evalRight]

@[simp, grind =]
theorem evalRight_rename_inl (b : τ → R) (f : MvPolynomial σ R) :
    evalRight b (MvPolynomial.rename Sum.inl f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p x hp => simp [map_mul, hp]

@[simp, grind =]
theorem eval_evalRight (a : σ → R) (b : τ → R) (f : MvPolynomial (σ ⊕ τ) R) :
    MvPolynomial.eval a (evalRight b f) = MvPolynomial.eval (Sum.elim a b) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p z hp => cases z <;> simp [map_mul, hp]

/-- Partial evaluation of extension variables cannot increase the total degree of a polynomial. -/
theorem totalDegree_evalRight_le (b : τ → R) (f : MvPolynomial (σ ⊕ τ) R) :
    (evalRight (σ := σ) b f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [evalRight, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd m.support _).trans (le_trans ?_
    (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  cases z with
  | inl x =>
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (m (Sum.inl x)) (totalDegree_X_le_one x))
  | inr r => exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)

end CommRing

section DomainAndFieldAxioms

/-- Over a domain, any solution `a` of `F` with `booleanAxiom x ∈ F` maps `x` into `{0, 1}`. -/
theorem IsSolution.eval_booleanAxiom_eq_zero_or_one {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} {F : Finset (MvPolynomial σ R)} {a : σ → R} {x : σ}
    (hx : booleanAxiom x ∈ F) (ha : IsSolution F a) : a x = 0 ∨ a x = 1 := by
  have h0 : a x ^ 2 - a x = 0 := by simpa using ha (booleanAxiom x) hx
  have hmul : a x * (a x - 1) = 0 := by linear_combination h0
  exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

/-- The finite-field axiom polynomial $X_x^p - X_x$ over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def fieldAxiom (p : ℕ) {σ : Type*} (x : σ) : MvPolynomial σ (ZMod p) :=
  MvPolynomial.X x ^ p - MvPolynomial.X x

theorem fieldAxiom_def (p : ℕ) {σ : Type*} (x : σ) :
    fieldAxiom p x = MvPolynomial.X x ^ p - MvPolynomial.X x := rfl

/-- By Fermat's little theorem, `fieldAxiom p x` vanishes identically on `ZMod p` for prime `p`. -/
@[simp, grind =]
theorem eval_fieldAxiom_eq_zero {p : ℕ} [Fact p.Prime] {σ : Type*} (b : σ → ZMod p) (x : σ) :
    MvPolynomial.eval b (fieldAxiom p x) = 0 := by simp [fieldAxiom, ZMod.pow_card]

@[simp, grind =]
theorem evalRight_fieldAxiom_inr {p : ℕ} [Fact p.Prime] {σ τ : Type*} (b : τ → ZMod p) (r : τ) :
    evalRight (σ := σ) b (fieldAxiom p (Sum.inr r)) = 0 := by
  simp [fieldAxiom, map_sub, map_pow, ← MvPolynomial.C_pow, ZMod.pow_card]

end DomainAndFieldAxioms
end PolynomialSystems

section NSRefutation
variable {R : Type*} [CommRing R] {σ : Type*}

/-- A Nullstellensatz refutation of `F` assigns cofactors `coeff f` with
$\sum_{f \in F} \mathrm{coeff}(f) \cdot f = 1$. -/
structure NSRefutation (F : Finset (MvPolynomial σ R)) where
  /-- Cofactor polynomial $h_f$ attached to each $f$. -/
  coeff : MvPolynomial σ R → MvPolynomial σ R
  /-- Nullstellensatz algebraic identity $\sum_{f \in F} h_f \cdot f = 1$. -/
  sum_eq_one : ∑ f ∈ F, coeff f * f = 1

/-- Degree $\max_{f \in F} \deg(h_f \cdot f)$ of a Nullstellensatz refutation (`0` if `F = ∅`). -/
noncomputable def NSRefutation.degree {F : Finset (MvPolynomial σ R)} (L : NSRefutation F) : ℕ :=
  F.sup fun f ↦ (L.coeff f * f).totalDegree

theorem NSRefutation.degree_def {F : Finset (MvPolynomial σ R)} (L : NSRefutation F) :
    L.degree = F.sup fun f ↦ (L.coeff f * f).totalDegree := rfl

@[simp, grind =]
theorem NSRefutation.degree_le_iff {F : Finset (MvPolynomial σ R)} {L : NSRefutation F} {d : ℕ} :
    L.degree ≤ d ↔ ∀ f ∈ F, (L.coeff f * f).totalDegree ≤ d := Finset.sup_le_iff

/-- Each summand `L.coeff f * f` in `L` has total degree at most `L.degree`. -/
theorem NSRefutation.totalDegree_coeff_mul_le {F : Finset (MvPolynomial σ R)}
    (L : NSRefutation F) {f : MvPolynomial σ R} (hf : f ∈ F) :
    (L.coeff f * f).totalDegree ≤ L.degree :=
  Finset.le_sup (f := fun g ↦ (L.coeff g * g).totalDegree) hf

/-- Predicate asserting that `F` admits a Nullstellensatz refutation of degree at most `d`. -/
def HasNSRefutation (F : Finset (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∃ L : NSRefutation F, L.degree ≤ d

@[simp, grind =]
theorem hasNSRefutation_iff {F : Finset (MvPolynomial σ R)} {d : ℕ} :
    HasNSRefutation F d ↔ ∃ L : NSRefutation F, L.degree ≤ d := Iff.rfl

/-- Weakening a Nullstellensatz refutation along `F ⊆ G` without increasing its degree. -/
noncomputable def NSRefutation.mono {F G : Finset (MvPolynomial σ R)}
    (hFG : F ⊆ G) (L : NSRefutation F) : NSRefutation G where
  coeff f := @ite _ (f ∈ F) (Classical.propDecidable _) (L.coeff f) 0
  sum_eq_one := by
    have hmul : (∑ f ∈ G, @ite _ (f ∈ F) (Classical.propDecidable _) (L.coeff f) 0 * f) =
        ∑ f ∈ G, @ite _ (f ∈ F) (Classical.propDecidable _) (L.coeff f * f) 0 :=
      Finset.sum_congr rfl fun f _ ↦ by
        by_cases hf : f ∈ F
        · simp [ite_eq_left hf]
        · simp [ite_eq_right hf]
    rw [hmul]; classical
    have hconv : (∑ f ∈ G, @ite _ (f ∈ F) (Classical.propDecidable _) (L.coeff f * f) 0) =
        ∑ f ∈ G, if f ∈ F then L.coeff f * f else 0 := Finset.sum_congr rfl fun _ _ ↦ by congr
    rw [hconv, ← Finset.sum_filter]
    have hfilt : G.filter (· ∈ F) = F := Finset.ext fun f ↦
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun hf ↦ Finset.mem_filter.mpr ⟨hFG hf, hf⟩⟩
    rw [hfilt, L.sum_eq_one]

/-- Weakening an `NSRefutation` along `F ⊆ G` never increases its refutation degree. -/
theorem NSRefutation.degree_mono_le {F G : Finset (MvPolynomial σ R)}
    (hFG : F ⊆ G) (L : NSRefutation F) : (L.mono hFG).degree ≤ L.degree := by
  rw [NSRefutation.degree_le_iff]; intro f _; dsimp only [NSRefutation.mono]
  by_cases hfF : f ∈ F
  · rw [ite_eq_left hfF]; exact L.totalDegree_coeff_mul_le hfF
  · rw [ite_eq_right hfF]; simp

/-- Monotonicity of `HasNSRefutation` in both `F ⊆ G` and `d₁ ≤ d₂`. -/
theorem HasNSRefutation.mono {F G : Finset (MvPolynomial σ R)} {d₁ d₂ : ℕ}
    (hFG : F ⊆ G) (hd : d₁ ≤ d₂) (hF : HasNSRefutation F d₁) : HasNSRefutation G d₂ :=
  let ⟨L, hL⟩ := hF; ⟨L.mono hFG, (L.degree_mono_le hFG).trans (hL.trans hd)⟩

/-- Soundness: over a nontrivial commutative ring, any system with an `NSRefutation` is unsolvable.
-/
theorem NSRefutation.isUnsolvable [Nontrivial R] {F : Finset (MvPolynomial σ R)}
    (L : NSRefutation F) : IsUnsolvable F := by
  rintro ⟨a, ha⟩; refine one_ne_zero (α := R) ?_
  calc (1 : R) = MvPolynomial.eval a (∑ f ∈ F, L.coeff f * f) := by simp [L.sum_eq_one]
    _ = ∑ f ∈ F, MvPolynomial.eval a (L.coeff f) * MvPolynomial.eval a f := by
          simp [map_sum, map_mul]
    _ = 0 := Finset.sum_eq_zero fun f hf ↦ by simp [ha f hf]

/-- Soundness of `HasNSRefutation` over a nontrivial commutative ring. -/
theorem HasNSRefutation.isUnsolvable [Nontrivial R] {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (h : HasNSRefutation F d) : IsUnsolvable F := let ⟨L, _⟩ := h; L.isUnsolvable

end NSRefutation

section Designs
section CommRing

/-- A degree-`d` design for `F` over `R` is an `R`-linear functional on
`MvPolynomial.restrictTotalDegree σ R d` mapping `1 ↦ 1` and annihilating degree-`≤ d` multiples
of `F`. -/
@[ext]
structure Design (R : Type*) [CommRing R] {σ : Type*}
    (F : Finset (MvPolynomial σ R)) (d : ℕ) where
  /-- Underlying `R`-linear functional on polynomials of total degree at most `d`. -/
  toLinearMap : MvPolynomial.restrictTotalDegree σ R d →ₗ[R] R
  /-- Normalization condition $\omega(1) = 1$. -/
  map_one' : toLinearMap ⟨1, (MvPolynomial.mem_restrictTotalDegree σ d 1).mpr (by simp)⟩ = 1
  /-- Ideal-annihilation up to degree `d`: $\omega(f g) = 0$ for $f \in F$ and $\deg(f g) \le d$. -/
  map_mul_mem' : ∀ f ∈ F, ∀ g : MvPolynomial σ R, (hfg : (f * g).totalDegree ≤ d) →
    toLinearMap ⟨f * g, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hfg⟩ = 0

variable {R : Type*} [CommRing R] {σ : Type*}

/-- Totalized evaluation of a degree-`d` design `ω`, returning `0` when `g.totalDegree > d`. -/
noncomputable def Design.eval {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) (g : MvPolynomial σ R) : R :=
  @dite _ (g.totalDegree ≤ d) (Classical.propDecidable _)
    (fun hg ↦ ω.toLinearMap ⟨g, (MvPolynomial.mem_restrictTotalDegree σ d g).mpr hg⟩) (fun _ ↦ 0)

theorem Design.eval_def {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) (g : MvPolynomial σ R) :
    ω.eval g = @dite _ (g.totalDegree ≤ d) (Classical.propDecidable _)
      (fun hg ↦ ω.toLinearMap ⟨g, (MvPolynomial.mem_restrictTotalDegree σ d g).mpr hg⟩)
      (fun _ ↦ 0) := rfl

/-- On polynomials of total degree at most `d`, `ω.eval g` agrees with `ω.toLinearMap`. -/
theorem Design.eval_of_le {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) {g : MvPolynomial σ R} (hg : g.totalDegree ≤ d) :
    ω.eval g = ω.toLinearMap ⟨g, (MvPolynomial.mem_restrictTotalDegree σ d g).mpr hg⟩ :=
  dite_eq_left hg

@[simp, grind =]
theorem Design.toLinearMap_apply {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) (g : MvPolynomial.restrictTotalDegree σ R d) :
    ω.toLinearMap g = ω.eval g.1 :=
  (ω.eval_of_le ((MvPolynomial.mem_restrictTotalDegree σ d g.1).mp g.2)).symm

@[simp, grind =]
theorem Design.eval_one {F : Finset (MvPolynomial σ R)} {d : ℕ} (ω : Design R F d) :
    ω.eval 1 = 1 := by rw [ω.eval_of_le (by simp), ω.map_one']

@[simp, grind =]
theorem Design.eval_zero {F : Finset (MvPolynomial σ R)} {d : ℕ} (ω : Design R F d) :
    ω.eval 0 = 0 := by rw [ω.eval_of_le (by simp)]; exact ω.toLinearMap.map_zero

@[simp, grind =]
theorem Design.eval_C {F : Finset (MvPolynomial σ R)} {d : ℕ} (ω : Design R F d) (c : R) :
    ω.eval (MvPolynomial.C c) = c := by
  have hc : (MvPolynomial.C c : MvPolynomial σ R).totalDegree ≤ d := by simp
  rw [ω.eval_of_le hc]
  have hsub : (⟨MvPolynomial.C c, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hc⟩ :
      MvPolynomial.restrictTotalDegree σ R d) =
        c • ⟨1, (MvPolynomial.mem_restrictTotalDegree σ d 1).mpr (by simp)⟩ := by
    ext; simp [Algebra.smul_def]
  rw [hsub, ω.toLinearMap.map_smul, ω.map_one', smul_eq_mul, mul_one]

/-- Additivity of `Design.eval` on polynomials of total degree at most `d`. -/
theorem Design.eval_add {F : Finset (MvPolynomial σ R)} {d : ℕ} (ω : Design R F d)
    {g₁ g₂ : MvPolynomial σ R} (hg₁ : g₁.totalDegree ≤ d) (hg₂ : g₂.totalDegree ≤ d) :
    ω.eval (g₁ + g₂) = ω.eval g₁ + ω.eval g₂ := by
  rw [ω.eval_of_le ((MvPolynomial.totalDegree_add g₁ g₂).trans (max_le hg₁ hg₂)),
    ω.eval_of_le hg₁, ω.eval_of_le hg₂]
  exact ω.toLinearMap.map_add ⟨g₁, (MvPolynomial.mem_restrictTotalDegree σ d g₁).mpr hg₁⟩
    ⟨g₂, (MvPolynomial.mem_restrictTotalDegree σ d g₂).mpr hg₂⟩

/-- `R`-homogeneity of `Design.eval` on polynomials of total degree at most `d`. -/
theorem Design.eval_smul {F : Finset (MvPolynomial σ R)} {d : ℕ} (ω : Design R F d)
    (c : R) {g : MvPolynomial σ R} (hg : g.totalDegree ≤ d) :
    ω.eval (c • g) = c * ω.eval g := by
  rw [ω.eval_of_le ((MvPolynomial.totalDegree_smul_le c g).trans hg), ω.eval_of_le hg]
  simpa [smul_eq_mul] using
    ω.toLinearMap.map_smul c ⟨g, (MvPolynomial.mem_restrictTotalDegree σ d g).mpr hg⟩

/-- Finite-sum linearity of `Design.eval` when every summand has total degree at most `d`. -/
theorem Design.eval_sum {ι : Type*} {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) (s : Finset ι) (g : ι → MvPolynomial σ R)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    ω.eval (∑ i ∈ s, g i) = ∑ i ∈ s, ω.eval (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_deg : ∀ i ∈ s, (g i).totalDegree ≤ d := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ω.eval_add (hg a (Finset.mem_insert_self a s))
      (MvPolynomial.totalDegree_finsetSum_le hs_deg), ih hs_deg, Finset.sum_insert ha]

/-- Ideal-annihilation on the left: `ω.eval (f * g) = 0` when `f ∈ F` and `deg(f * g) ≤ d`. -/
theorem Design.eval_mul_of_mem {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) {f : MvPolynomial σ R} (hf : f ∈ F)
    (g : MvPolynomial σ R) (hfg : (f * g).totalDegree ≤ d) : ω.eval (f * g) = 0 := by
  rw [ω.eval_of_le hfg]; exact ω.map_mul_mem' f hf g hfg

/-- Ideal-annihilation on the right: `ω.eval (g * f) = 0` when `f ∈ F` and `deg(g * f) ≤ d`. -/
theorem Design.eval_mul_of_mem_right {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) (g : MvPolynomial σ R) {f : MvPolynomial σ R} (hf : f ∈ F)
    (hgf : (g * f).totalDegree ≤ d) : ω.eval (g * f) = 0 := by
  rw [mul_comm] at hgf ⊢; exact ω.eval_mul_of_mem hf g hgf

/-- Every solution `a : σ → R` of `F` induces a degree-`d` design via polynomial evaluation. -/
noncomputable def Design.ofSolution {F : Finset (MvPolynomial σ R)} (d : ℕ)
    {a : σ → R} (ha : IsSolution F a) : Design R F d where
  toLinearMap :=
    (MvPolynomial.aeval a).toLinearMap.comp (MvPolynomial.restrictTotalDegree σ R d).subtype
  map_one' := by simp
  map_mul_mem' f hf g _ := by
    change MvPolynomial.aeval a (f * g) = 0
    rw [map_mul, MvPolynomial.aeval_eq_eval, ha f hf, zero_mul]

@[simp, grind =]
theorem Design.ofSolution_toLinearMap_apply {F : Finset (MvPolynomial σ R)} {d : ℕ}
    {a : σ → R} (ha : IsSolution F a) (g : MvPolynomial.restrictTotalDegree σ R d) :
    (Design.ofSolution d ha).toLinearMap g = MvPolynomial.eval a g.1 := rfl

/-- On polynomials of degree at most `d`, `Design.ofSolution` equals `MvPolynomial.eval a`. -/
theorem Design.ofSolution_eval_of_le {F : Finset (MvPolynomial σ R)} {d : ℕ}
    {a : σ → R} (ha : IsSolution F a) {g : MvPolynomial σ R} (hg : g.totalDegree ≤ d) :
    (Design.ofSolution d ha).eval g = MvPolynomial.eval a g :=
  (Design.ofSolution d ha).eval_of_le hg

/-- Weak Nullstellensatz–design duality: over a nontrivial commutative ring, any degree-`d` design
for `F` rules out degree-`d` Nullstellensatz refutations of `F`. -/
theorem Design.not_hasNSRefutation [Nontrivial R] {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) : ¬ HasNSRefutation F d := by
  rintro ⟨L, hL⟩
  have hdeg : ∀ f ∈ F, (L.coeff f * f).totalDegree ≤ d := NSRefutation.degree_le_iff.mp hL
  refine one_ne_zero (α := R) ?_
  calc (1 : R) = ω.eval (∑ f ∈ F, L.coeff f * f) := by rw [L.sum_eq_one, ω.eval_one]
    _ = ∑ f ∈ F, ω.eval (L.coeff f * f) := ω.eval_sum F (fun f ↦ L.coeff f * f) hdeg
    _ = 0 := Finset.sum_eq_zero fun f hf ↦ ω.eval_mul_of_mem_right (L.coeff f) hf (hdeg f hf)

/-- A conflict pair `(g₁, g₂)` for `ω` consists of bounded-degree polynomials whose product also
has degree `≤ d` while `ω.eval g₁ * ω.eval g₂ ≠ ω.eval (g₁ * g₂)`. -/
def Design.IsConflictPair {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (ω : Design R F d) (g₁ g₂ : MvPolynomial σ R) : Prop :=
  g₁.totalDegree ≤ d ∧ g₂.totalDegree ≤ d ∧ (g₁ * g₂).totalDegree ≤ d ∧
    ω.eval g₁ * ω.eval g₂ ≠ ω.eval (g₁ * g₂)

@[simp, grind =]
theorem Design.isConflictPair_iff {F : Finset (MvPolynomial σ R)} {d : ℕ}
    {ω : Design R F d} {g₁ g₂ : MvPolynomial σ R} :
    ω.IsConflictPair g₁ g₂ ↔ g₁.totalDegree ≤ d ∧ g₂.totalDegree ≤ d ∧
      (g₁ * g₂).totalDegree ≤ d ∧ ω.eval g₁ * ω.eval g₂ ≠ ω.eval (g₁ * g₂) := Iff.rfl

/-- A design induced by a genuine solution `a` of `F` has no conflict pairs. -/
theorem Design.not_isConflictPair_ofSolution {F : Finset (MvPolynomial σ R)} {d : ℕ}
    {a : σ → R} (ha : IsSolution F a) (g₁ g₂ : MvPolynomial σ R) :
    ¬ (Design.ofSolution d ha).IsConflictPair g₁ g₂ := fun ⟨hg₁, hg₂, hg₁₂, hne⟩ ↦ hne (by
  rw [Design.ofSolution_eval_of_le ha hg₁, Design.ofSolution_eval_of_le ha hg₂,
    Design.ofSolution_eval_of_le ha hg₁₂, map_mul])

private lemma single_add_sub_single_one {m : σ →₀ ℕ} {x : σ} (hx : 0 < m x) :
    Finsupp.single x 1 + (m - Finsupp.single x 1) = m := by
  ext y; classical
  rcases eq_or_ne y x with rfl | hne
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne]; omega

private lemma eval_monomial_eq_of_no_conflict {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (hd : 1 ≤ d) (ω : Design R F d)
    (hno : ∀ g₁ g₂ : MvPolynomial σ R, ¬ ω.IsConflictPair g₁ g₂) :
    ∀ k ≤ d, ∀ (m : σ →₀ ℕ), (m.sum fun _ e ↦ e) = k → ∀ c : R,
      ω.eval (MvPolynomial.monomial m c) =
        MvPolynomial.eval (fun x ↦ ω.eval (MvPolynomial.X x)) (MvPolynomial.monomial m c) := by
  intro k; induction k with
  | zero =>
    intro _ m hm c
    have hm0 : m = 0 := by
      ext x; by_contra hne
      have hpos : 0 < m x := Nat.pos_of_ne_zero hne
      have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hne)
      change m x ≤ m.sum fun _ e ↦ e at hle; omega
    subst hm0; rw [MvPolynomial.monomial_zero', ω.eval_C, MvPolynomial.eval_C]
  | succ k ih =>
    intro hkd m hm c
    have hsupp : m.support.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (m.sum fun _ e ↦ e) = 0 := by simp [Finsupp.sum, hempty]
      omega
    obtain ⟨x, hx⟩ := hsupp
    have hx_pos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    set m' : σ →₀ ℕ := m - Finsupp.single x 1
    have hm'_sum : (m'.sum fun _ e ↦ e) = k := by
      have hs := congrArg (fun n : σ →₀ ℕ ↦ n.sum fun _ e ↦ e) (single_add_sub_single_one hx_pos)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl] at hs
      change 1 + (m'.sum fun _ e ↦ e) = m.sum fun _ e ↦ e at hs; omega
    have hX_deg : (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ d :=
      (totalDegree_X_le_one x).trans hd
    have hm'_deg : (MvPolynomial.monomial m' c).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_monomial_le m' c).trans (by change (m'.sum fun _ e ↦ e) ≤ d; omega)
    have hmul_eq : MvPolynomial.monomial m c = MvPolynomial.X x * MvPolynomial.monomial m' c := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        single_add_sub_single_one hx_pos]
    have hm_deg : (MvPolynomial.X x * MvPolynomial.monomial m' c).totalDegree ≤ d := by
      rw [← hmul_eq]
      exact (MvPolynomial.totalDegree_monomial_le m c).trans
        (by change (m.sum fun _ e ↦ e) ≤ d; omega)
    have hmul_eval : ω.eval (MvPolynomial.X x) * ω.eval (MvPolynomial.monomial m' c) =
        ω.eval (MvPolynomial.X x * MvPolynomial.monomial m' c) := by
      by_contra hne; exact hno _ _ ⟨hX_deg, hm'_deg, hm_deg, hne⟩
    rw [hmul_eq, ← hmul_eval, ih (Nat.le_of_succ_le hkd) m' hm'_sum c, map_mul, MvPolynomial.eval_X]

/-- If `F` is unsolvable over `R`, `1 ≤ d`, and every polynomial in `F` has total degree at most
`d`, then every degree-`d` design `ω` for `F` admits a conflict pair `(g₁, g₂)`. -/
theorem Design.exists_isConflictPair_of_isUnsolvable {F : Finset (MvPolynomial σ R)} {d : ℕ}
    (hUnsat : IsUnsolvable F) (hd : 1 ≤ d) (hFdeg : ∀ f ∈ F, f.totalDegree ≤ d)
    (ω : Design R F d) : ∃ g₁ g₂ : MvPolynomial σ R, ω.IsConflictPair g₁ g₂ := by
  by_contra hno'; push Not at hno'
  let a : σ → R := fun x ↦ ω.eval (MvPolynomial.X x)
  have heval : ∀ g : MvPolynomial σ R, g.totalDegree ≤ d → ω.eval g = MvPolynomial.eval a g := by
    intro g hg; classical
    conv_lhs => rw [g.as_sum]
    conv_rhs => rw [g.as_sum]
    rw [map_sum, ω.eval_sum g.support _ fun m hm ↦
      (MvPolynomial.totalDegree_monomial_le m _).trans ((MvPolynomial.le_totalDegree hm).trans hg)]
    exact Finset.sum_congr rfl fun m hm ↦ eval_monomial_eq_of_no_conflict hd ω hno'
      (m.sum fun _ e ↦ e) ((MvPolynomial.le_totalDegree hm).trans hg) m rfl _
  refine hUnsat ⟨a, fun f hf ↦ ?_⟩
  rw [← heval f (hFdeg f hf)]; simpa using ω.eval_mul_of_mem hf 1 (by simpa using hFdeg f hf)

end CommRing

section ZMod

/-- Over `ZMod p`, any additive map `ω : MvPolynomial.restrictTotalDegree σ (ZMod p) d →+ ZMod p`
fixing constants `ω (C a) = a` and annihilating degree-`≤ d` multiples of `F` defines a
`Design (ZMod p) F d`. -/
noncomputable def Design.ofAdditiveZMod {p : ℕ} {σ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} {d : ℕ}
    (ω : MvPolynomial.restrictTotalDegree σ (ZMod p) d →+ ZMod p)
    (hconst : ∀ a : ZMod p,
      ω ⟨MvPolynomial.C a, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (by simp)⟩ = a)
    (hmul : ∀ f ∈ F, ∀ g : MvPolynomial σ (ZMod p), (hfg : (f * g).totalDegree ≤ d) →
      ω ⟨f * g, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hfg⟩ = 0) :
    Design (ZMod p) F d where
  toLinearMap :=
    { toAddHom := ω.toAddHom
      map_smul' := fun c x ↦ by
        cases p with
        | zero => exact ω.toIntLinearMap.map_smul c x
        | succ p' =>
          change ω (c • x) = c * ω x
          conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod (p' + 1))]
          rw [map_nsmul ω c.val x, ← Nat.cast_smul_eq_nsmul (ZMod (p' + 1)), smul_eq_mul,
            ZMod.natCast_zmod_val] }
  map_one' := by simpa using hconst 1
  map_mul_mem' := hmul

@[simp, grind =]
theorem Design.ofAdditiveZMod_toLinearMap_apply {p : ℕ} {σ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} {d : ℕ}
    (ω : MvPolynomial.restrictTotalDegree σ (ZMod p) d →+ ZMod p)
    (hconst : ∀ a : ZMod p,
      ω ⟨MvPolynomial.C a, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr (by simp)⟩ = a)
    (hmul : ∀ f ∈ F, ∀ g : MvPolynomial σ (ZMod p), (hfg : (f * g).totalDegree ≤ d) →
      ω ⟨f * g, (MvPolynomial.mem_restrictTotalDegree σ d _).mpr hfg⟩ = 0)
    (x : MvPolynomial.restrictTotalDegree σ (ZMod p) d) :
    (Design.ofAdditiveZMod ω hconst hmul).toLinearMap x = ω x := rfl
end ZMod
end Designs

section PolyTree

/-- Polynomial decision tree of query degree at most `d` over `R` in variables `σ` with leaf
labels in `I`. -/
inductive PolyTree (R : Type*) [CommRing R] (σ : Type*) (d : ℕ) (I : Type*) where
  /-- Leaf node returning a label in `I`. -/
  | leaf (label : I) : PolyTree R σ d I
  /-- Internal query node asking for the value of `query` and branching on `R`. -/
  | branch (query : MvPolynomial.restrictTotalDegree σ R d)
      (children : R → PolyTree R σ d I) : PolyTree R σ d I

section Basic

variable {R : Type*} [CommRing R] {σ : Type*} {d : ℕ} {I J : Type*}

/-- Recursive predicate asserting that every root-to-leaf path in `T` makes at most `e` queries. -/
def PolyTree.HeightLE : ℕ → PolyTree R σ d I → Prop
  | _, .leaf _ => True
  | 0, .branch _ _ => False
  | e + 1, .branch _ ch => ∀ a : R, PolyTree.HeightLE e (ch a)

@[simp]
theorem PolyTree.heightLE_leaf (e : ℕ) (label : I) :
    (PolyTree.leaf label : PolyTree R σ d I).HeightLE e := by simp [PolyTree.HeightLE]

@[simp]
theorem PolyTree.not_heightLE_zero_branch
    (q : MvPolynomial.restrictTotalDegree σ R d) (ch : R → PolyTree R σ d I) :
    ¬ (PolyTree.branch q ch).HeightLE 0 := by simp [PolyTree.HeightLE]

@[simp, grind =]
theorem PolyTree.heightLE_succ_branch (e : ℕ)
    (q : MvPolynomial.restrictTotalDegree σ R d) (ch : R → PolyTree R σ d I) :
    (PolyTree.branch q ch).HeightLE (e + 1) ↔ ∀ a : R, (ch a).HeightLE e := Iff.rfl

/-- Upward monotonicity of `PolyTree.HeightLE` in the height bound `e₁ ≤ e₂`. -/
theorem PolyTree.HeightLE.mono {e₁ e₂ : ℕ} {T : PolyTree R σ d I}
    (h : T.HeightLE e₁) (he : e₁ ≤ e₂) : T.HeightLE e₂ := by
  induction T generalizing e₁ e₂ with
  | leaf _ => simp
  | branch q ch ih =>
    cases e₁ with
    | zero => cases h
    | succ e₁' =>
      cases e₂ with
      | zero => omega
      | succ e₂' => exact fun a ↦ ih a (h a) (by omega)

/-- Exact height of a polynomial decision tree over a finite ring `R`. -/
def PolyTree.height [Fintype R] : PolyTree R σ d I → ℕ
  | .leaf _ => 0
  | .branch _ ch => (Finset.univ.sup fun a : R ↦ (ch a).height) + 1

@[simp, grind =]
theorem PolyTree.height_leaf [Fintype R] (label : I) :
    (PolyTree.leaf label : PolyTree R σ d I).height = 0 := rfl

@[simp, grind =]
theorem PolyTree.height_branch [Fintype R]
    (q : MvPolynomial.restrictTotalDegree σ R d) (ch : R → PolyTree R σ d I) :
    (PolyTree.branch q ch).height = (Finset.univ.sup fun a : R ↦ (ch a).height) + 1 := rfl

/-- Over a finite ring `R`, `T.height ≤ e` coincides with `T.HeightLE e`. -/
@[simp, grind =]
theorem PolyTree.height_le_iff [Fintype R] {T : PolyTree R σ d I} {e : ℕ} :
    T.height ≤ e ↔ T.HeightLE e := by
  induction T generalizing e with
  | leaf _ => simp
  | branch q ch ih =>
    cases e with
    | zero => simp
    | succ e' =>
      simp only [PolyTree.height_branch, Nat.add_le_add_iff_right, Finset.sup_le_iff,
        Finset.mem_univ, forall_true_left, PolyTree.heightLE_succ_branch]
      exact forall_congr' fun a ↦ ih a

/-- Evaluation of `T` against an oracle `ω : MvPolynomial.restrictTotalDegree σ R d → R`. -/
def PolyTree.eval : PolyTree R σ d I → (MvPolynomial.restrictTotalDegree σ R d → R) → I
  | .leaf label, _ => label
  | .branch q ch, ω => (ch (ω q)).eval ω

@[simp, grind =]
theorem PolyTree.eval_leaf (label : I) (ω : MvPolynomial.restrictTotalDegree σ R d → R) :
    (PolyTree.leaf label : PolyTree R σ d I).eval ω = label := rfl

@[simp, grind =]
theorem PolyTree.eval_branch (q : MvPolynomial.restrictTotalDegree σ R d)
    (ch : R → PolyTree R σ d I) (ω : MvPolynomial.restrictTotalDegree σ R d → R) :
    (PolyTree.branch q ch).eval ω = (ch (ω q)).eval ω := rfl

/-- Monadic composition of polynomial decision trees, grafting `k label` at each leaf. -/
def PolyTree.bind : PolyTree R σ d I → (I → PolyTree R σ d J) → PolyTree R σ d J
  | .leaf label, k => k label
  | .branch q ch, k => .branch q fun a ↦ (ch a).bind k

@[simp, grind =]
theorem PolyTree.bind_leaf (label : I) (k : I → PolyTree R σ d J) :
    (PolyTree.leaf label : PolyTree R σ d I).bind k = k label := rfl

@[simp, grind =]
theorem PolyTree.bind_branch (q : MvPolynomial.restrictTotalDegree σ R d)
    (ch : R → PolyTree R σ d I) (k : I → PolyTree R σ d J) :
    (PolyTree.branch q ch).bind k = .branch q fun a ↦ (ch a).bind k := rfl

/-- Evaluating `T.bind k` against `ω` evaluates `T` and then `k (T.eval ω)` against `ω`. -/
@[simp, grind =]
theorem PolyTree.eval_bind (T : PolyTree R σ d I) (k : I → PolyTree R σ d J)
    (ω : MvPolynomial.restrictTotalDegree σ R d → R) :
    (T.bind k).eval ω = (k (T.eval ω)).eval ω := by
  induction T with
  | leaf _ => rfl
  | branch q ch ih => exact ih (ω q)

/-- Grafting trees of height `≤ e₂` onto a tree of height `≤ e₁` has height `≤ e₁ + e₂`. -/
theorem PolyTree.HeightLE.bind {e₁ e₂ : ℕ} {T : PolyTree R σ d I} {k : I → PolyTree R σ d J}
    (hT : T.HeightLE e₁) (hk : ∀ i : I, (k i).HeightLE e₂) : (T.bind k).HeightLE (e₁ + e₂) := by
  induction T generalizing e₁ with
  | leaf label => exact (hk label).mono (Nat.le_add_left e₂ e₁)
  | branch q ch ih =>
    cases e₁ with
    | zero => cases hT
    | succ e₁' => rw [Nat.succ_add]; exact fun a ↦ ih a (hT a)

end Basic

section BinarySearch

variable {R : Type*} [CommRing R] {σ α : Type*} {d : ℕ}

private lemma clog_two_half_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) < Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) < Nat.clog 2 n := by
  rw [Nat.clog_of_two_le (by decide) hn]
  have h1 : n / 2 ≤ (n + 2 - 1) / 2 := Nat.div_le_div_right (by omega)
  have h2 : n - n / 2 = (n + 2 - 1) / 2 := by omega
  exact ⟨Nat.lt_succ_of_le (Nat.clog_mono_right 2 h1), h2 ▸ Nat.lt_succ_self _⟩

/-- Binary-search polynomial decision tree over `l : List α` with query map `f`, isolating `a ∈ l`
with `ω (f a) ≠ 0` whenever an additive map `ω` satisfies `ω (l.map f).sum ≠ 0`. -/
noncomputable def PolyTree.binarySearchIndex (default : α)
    (f : α → MvPolynomial.restrictTotalDegree σ R d) : List α → PolyTree R σ d α
  | [] => .leaf default
  | [a] => .leaf a
  | a :: b :: rest =>
      let l := a :: b :: rest; let mid := l.length / 2
      .branch ((l.take mid).map f).sum fun v ↦
        @ite _ (v = 0) (Classical.propDecidable _)
          (PolyTree.binarySearchIndex default f (l.drop mid))
          (PolyTree.binarySearchIndex default f (l.take mid))
termination_by l => l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- `PolyTree.binarySearchIndex` has height at most `⌈log₂ |l|⌉` (`Nat.clog 2 l.length`). -/
theorem PolyTree.heightLE_binarySearchIndex (default : α)
    (f : α → MvPolynomial.restrictTotalDegree σ R d) (l : List α) :
    (PolyTree.binarySearchIndex default f l).HeightLE (Nat.clog 2 l.length) := by
  match l with
  | [] => simp [PolyTree.binarySearchIndex]
  | [a] => simp [PolyTree.binarySearchIndex]
  | a :: b :: rest =>
    set l' := a :: b :: rest
    have hl' : 2 ≤ l'.length := by simp [l']
    obtain ⟨hleft_lt, hright_lt⟩ := clog_two_half_lt hl'
    have hpos : 0 < Nat.clog 2 l'.length := Nat.clog_pos (by decide) hl'
    obtain ⟨e, he⟩ : ∃ e, Nat.clog 2 l'.length = e + 1 := ⟨Nat.clog 2 l'.length - 1, by omega⟩
    rw [PolyTree.binarySearchIndex, he]; intro v; dsimp only
    by_cases hv : v = 0
    · rw [ite_eq_left hv]
      have hrec := PolyTree.heightLE_binarySearchIndex default f (l'.drop (l'.length / 2))
      rw [List.length_drop] at hrec; exact hrec.mono (by omega)
    · rw [ite_eq_right hv]
      have hrec := PolyTree.heightLE_binarySearchIndex default f (l'.take (l'.length / 2))
      rw [List.length_take_of_le (Nat.div_le_self _ _)] at hrec; exact hrec.mono (by omega)
termination_by l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- If an additive map `ω` satisfies `ω (l.map f).sum ≠ 0`, `PolyTree.binarySearchIndex` reaches an
element `a ∈ l` with `ω (f a) ≠ 0`. -/
theorem PolyTree.binarySearchIndex_spec (default : α)
    (f : α → MvPolynomial.restrictTotalDegree σ R d) (l : List α)
    (ω : MvPolynomial.restrictTotalDegree σ R d →+ R) (hsum : ω (l.map f).sum ≠ 0) :
    let a := (PolyTree.binarySearchIndex default f l).eval ω
    a ∈ l ∧ ω (f a) ≠ 0 := by
  match l with
  | [] => exact False.elim (hsum (by simp))
  | [a] =>
    rw [PolyTree.binarySearchIndex, PolyTree.eval_leaf]; exact ⟨by simp, by simpa using hsum⟩
  | a :: b :: rest =>
    set l' := a :: b :: rest; set mid := l'.length / 2
    have hsum_split : ω ((l'.take mid).map f).sum + ω ((l'.drop mid).map f).sum ≠ 0 := by
      rw [← map_add, ← List.sum_append, ← List.map_append, List.take_append_drop]; exact hsum
    rw [PolyTree.binarySearchIndex, PolyTree.eval_branch]
    by_cases hv : ω ((l'.take mid).map f).sum = 0
    · rw [ite_eq_left hv]
      have hr : ω ((l'.drop mid).map f).sum ≠ 0 := fun hr0 ↦ hsum_split (by rw [hv, hr0, add_zero])
      obtain ⟨hmem, hne⟩ := PolyTree.binarySearchIndex_spec default f (l'.drop mid) ω hr
      exact ⟨List.mem_of_mem_drop hmem, hne⟩
    · rw [ite_eq_right hv]
      obtain ⟨hmem, hne⟩ := PolyTree.binarySearchIndex_spec default f (l'.take mid) ω hv
      exact ⟨List.mem_of_mem_take hmem, hne⟩
termination_by l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Binary-search polynomial decision tree over `List (MvPolynomial.restrictTotalDegree σ R d)`. -/
noncomputable def PolyTree.binarySearchList (default : MvPolynomial.restrictTotalDegree σ R d)
    (l : List (MvPolynomial.restrictTotalDegree σ R d)) :
    PolyTree R σ d (MvPolynomial.restrictTotalDegree σ R d) :=
  PolyTree.binarySearchIndex default id l

theorem PolyTree.binarySearchList_def (default : MvPolynomial.restrictTotalDegree σ R d)
    (l : List (MvPolynomial.restrictTotalDegree σ R d)) :
    PolyTree.binarySearchList default l = PolyTree.binarySearchIndex default id l := rfl

/-- `PolyTree.binarySearchList` has height at most `Nat.clog 2 l.length`. -/
theorem PolyTree.heightLE_binarySearchList (default : MvPolynomial.restrictTotalDegree σ R d)
    (l : List (MvPolynomial.restrictTotalDegree σ R d)) :
    (PolyTree.binarySearchList default l).HeightLE (Nat.clog 2 l.length) :=
  PolyTree.heightLE_binarySearchIndex default id l

/-- If an additive map `ω` satisfies `ω l.sum ≠ 0`, `PolyTree.binarySearchList` finds `g ∈ l` with
`ω g ≠ 0`. -/
theorem PolyTree.binarySearchList_spec (default : MvPolynomial.restrictTotalDegree σ R d)
    (l : List (MvPolynomial.restrictTotalDegree σ R d))
    (ω : MvPolynomial.restrictTotalDegree σ R d →+ R) (hsum : ω l.sum ≠ 0) :
    let g := (PolyTree.binarySearchList default l).eval ω
    g ∈ l ∧ ω g ≠ 0 := by
  simpa [PolyTree.binarySearchList] using
    PolyTree.binarySearchIndex_spec default id l ω (by simpa using hsum)

end BinarySearch
end PolyTree

section PseudoSolutions
section General
variable {R : Type*} [CommRing R] {σ : Type*}

/-- Krajíček's `(d, e, γ)`-pseudo-solution of `F`: a nonempty finite set `Ω` of degree-`d` designs
such that for every height-`≤ e` polynomial decision tree `T` outputting pairs, at least a
`γ`-fraction of `ω ∈ Ω` do not have `T(ω)` as a conflict pair. -/
def IsPseudoSolution (F : Finset (MvPolynomial σ R)) (d e : ℕ) (γ : ℝ)
    (Ω : Finset (Design R F d)) : Prop :=
  Ω.Nonempty ∧ ∀ T : PolyTree R σ d (MvPolynomial σ R × MvPolynomial σ R), T.HeightLE e →
    γ * (Ω.card : ℝ) ≤ ((@Finset.filter (Design R F d)
      (fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1 (T.eval ω.toLinearMap).2)
      (Classical.decPred _) Ω).card : ℝ)

@[simp, grind =]
theorem isPseudoSolution_iff {F : Finset (MvPolynomial σ R)} {d e : ℕ} {γ : ℝ}
    {Ω : Finset (Design R F d)} :
    IsPseudoSolution F d e γ Ω ↔ Ω.Nonempty ∧
      ∀ T : PolyTree R σ d (MvPolynomial σ R × MvPolynomial σ R), T.HeightLE e →
        γ * (Ω.card : ℝ) ≤ ((@Finset.filter (Design R F d)
          (fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1 (T.eval ω.toLinearMap).2)
          (Classical.decPred _) Ω).card : ℝ) := Iff.rfl

/-- Normalized probability characterization of `IsPseudoSolution` via division by `(Ω.card : ℝ)`. -/
theorem isPseudoSolution_iff_div {F : Finset (MvPolynomial σ R)} {d e : ℕ} {γ : ℝ}
    {Ω : Finset (Design R F d)} :
    IsPseudoSolution F d e γ Ω ↔ Ω.Nonempty ∧
      ∀ T : PolyTree R σ d (MvPolynomial σ R × MvPolynomial σ R), T.HeightLE e →
        γ ≤ ((@Finset.filter (Design R F d)
          (fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1 (T.eval ω.toLinearMap).2)
          (Classical.decPred _) Ω).card : ℝ) / (Ω.card : ℝ) :=
  and_congr_right fun hne ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    (le_div_iff₀ (Nat.cast_pos.mpr hne.card_pos)).symm

/-- Parameter monotonicity of `IsPseudoSolution` for `e' ≤ e` and `γ' ≤ γ`. -/
theorem isPseudoSolution_mono {F : Finset (MvPolynomial σ R)} {d e e' : ℕ} {γ γ' : ℝ}
    {Ω : Finset (Design R F d)} (hΩ : IsPseudoSolution F d e γ Ω)
    (he : e' ≤ e) (hγ : γ' ≤ γ) : IsPseudoSolution F d e' γ' Ω :=
  ⟨hΩ.1, fun T hT ↦
    (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg Ω.card)).trans (hΩ.2 T (hT.mono he))⟩

/-- Any genuine solution `a` of `F` yields a singleton `(d, e, 1)`-pseudo-solution. -/
theorem isPseudoSolution_singleton_ofSolution {F : Finset (MvPolynomial σ R)} (d e : ℕ)
    {a : σ → R} (ha : IsSolution F a) :
    IsPseudoSolution F d e 1 ({Design.ofSolution d ha} : Finset (Design R F d)) := by
  classical
  refine ⟨Finset.singleton_nonempty _, fun T _ ↦ ?_⟩
  have hfilt : @Finset.filter (Design R F d)
      (fun ω ↦ ¬ ω.IsConflictPair (T.eval ω.toLinearMap).1 (T.eval ω.toLinearMap).2)
      (Classical.decPred _) ({Design.ofSolution d ha} : Finset (Design R F d)) =
        {Design.ofSolution d ha} := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact Design.not_isConflictPair_ofSolution ha _ _
  rw [hfilt]; simp

end General

section ConcreteWitnesses

/-- Concrete positive witness: `{X 0 ^ 2 - X 0}` admits a `(d, e, 1)`-pseudo-solution. -/
theorem isPseudoSolution_booleanAxiom_singleton (R : Type*) [CommRing R] (d e : ℕ) :
    ∃ Ω : Finset (Design R ({booleanAxiom (0 : Fin 1)} : Finset (MvPolynomial (Fin 1) R)) d),
      IsPseudoSolution ({booleanAxiom (0 : Fin 1)} : Finset (MvPolynomial (Fin 1) R)) d e 1 Ω := by
  have ha : IsSolution ({booleanAxiom (0 : Fin 1)} : Finset (MvPolynomial (Fin 1) R))
      (fun _ : Fin 1 ↦ (0 : R)) := by rw [isSolution_singleton, eval_booleanAxiom]; ring
  exact ⟨{Design.ofSolution d ha}, isPseudoSolution_singleton_ofSolution d e ha⟩

/-- Concrete negative witness: over a nontrivial commutative ring `R`, any system containing `X 0`
and `1 - X 0` admits a degree-`1` Nullstellensatz refutation and hence no degree-`1` design. -/
theorem isEmpty_design_contradictoryLinear (R : Type*) [CommRing R] [Nontrivial R]
    {F : Finset (MvPolynomial (Fin 1) R)}
    (hx : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ∈ F)
    (hx1 : 1 - (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ∈ F) :
    IsEmpty (Design R F 1) := by
  classical
  refine ⟨fun ω ↦ ω.not_hasNSRefutation ?_⟩
  let x0 : MvPolynomial (Fin 1) R := MvPolynomial.X 0
  have hne : x0 ≠ 1 - x0 := fun heq ↦ by
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (0 : R))) heq; simp [x0] at h0
  have hsub : ({x0, 1 - x0} : Finset (MvPolynomial (Fin 1) R)) ⊆ F := fun g hg ↦ by
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact hx
    · rw [Finset.mem_singleton.mp hg']; exact hx1
  let L : NSRefutation ({x0, 1 - x0} : Finset (MvPolynomial (Fin 1) R)) :=
    { coeff := fun _ ↦ 1, sum_eq_one := by rw [Finset.sum_pair hne]; ring }
  refine HasNSRefutation.mono hsub le_rfl ⟨L, NSRefutation.degree_le_iff.mpr fun f hf ↦ ?_⟩
  rcases Finset.mem_insert.mp hf with rfl | hf'
  · dsimp [L]; rw [one_mul]; exact totalDegree_X_le_one 0
  · rw [Finset.mem_singleton.mp hf']; dsimp [L]; rw [one_mul]
    exact (MvPolynomial.totalDegree_sub 1 x0).trans (max_le (by simp) (totalDegree_X_le_one 0))

/-- Explicit negative witness: `{X 0, 1 - X 0}` over `ZMod 2` has no degree-`1` design. -/
theorem isEmpty_design_contradictoryLinear_zmod2 :
    IsEmpty (Design (ZMod 2) ({(MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)),
      1 - (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2))} :
      Finset (MvPolynomial (Fin 1) (ZMod 2))) 1) :=
  isEmpty_design_contradictoryLinear (ZMod 2)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end ConcreteWitnesses
end PseudoSolutions
end ProofComplexity
