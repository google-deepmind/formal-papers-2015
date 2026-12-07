module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiankun Ren, "Periodic measures are dense in
invariant measures for residually finite amenable group actions with specification",
arXiv:1509.09202 (v2), https://arxiv.org/abs/1509.09202. Original paper copyright (c) 2015
Xiankun Ren, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author or licensor is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Metrizable.Uniformity
public import Papers.arxiv_1509_09202.Defs

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sequences

/-!
# Specification Property for Algebraic Group Actions

Complete formalization of Section 4 and Theorem 1.2 of Xiankun Ren,
*"Periodic measures are dense in invariant measures for residually finite amenable group actions
with specification"* (`arXiv:1509.09202v2`):

1. **Pontryagin duality identification**: $\Gamma$-equivariant topological group homeomorphism
   between $X_f = \widehat{\mathbb{Z}\Gamma / \mathbb{Z}\Gamma f}$ (`AlgebraicPontryaginDual f`)
   and $\{x \in (\mathbb{R}/\mathbb{Z})^\Gamma \mid r_f x = 0\}$ (`AlgebraicSubshift f`).
2. **Bounded integer sequences, $\ell^1$-convolution, and homomorphic coding**: $\ell^\infty(\Gamma,
   \mathbb{Z})$ (`BoundedIntSeq`), bounded right $\ell^1$-convolution (`rightConvLpInfty`), torus
   projection (`projTorus`), coding $\xi = P \circ r_{f^{-1}}$ (`homomorphicCoding`), and bounded
   integer lifting (`exists_boundedIntSeq_homomorphicCoding_eq`, `homomorphicCoding_surjective`).
3. **Expansiveness, metrizability, and homoclinic asymptotics**: cofinite decay of expansive orbits
   (`tendsto_dist_smul_cofinite_of_expansive`), metrizability and expansiveness of $X_f$, and the
   homoclinic subgroup $\Delta(X_f)$ (`homoclinicSubgroup`).
4. **Shadowing, homoclinic approximation, and specification**: non-periodic shadowing
   (`exists_shadowing_patch_algebraicSubshift`), homoclinic approximation
   (`exists_homoclinic_approx_algebraicSubshift`), specification on $X_f$
   (`hasGroupSpecification_algebraicSubshift`, `hasGroupSpecification_algebraicPontryaginDual`), and
   the connected hyperbolic solenoid witness (`hasGroupSpecification_solenoid_int`).

## Main declarations

- `Papers.arxiv_1509_09202.algebraicPontryaginDualHomeomorph`,
  `algebraicPontryaginDualHomeomorph_mul`, `algebraicPontryaginDualHomeomorph_smul`
- `Papers.arxiv_1509_09202.boundedIntSeqSubgroup`, `BoundedIntSeq`, `BoundedIntSeq.supNorm`,
  `BoundedIntSeq.toLpInfty`, `lpInftyLeftShift`, `rightConvLpInfty`, `projTorus`,
  `homomorphicCoding`, `exists_boundedIntSeq_homomorphicCoding_eq`, `homomorphicCoding_surjective`
- `Papers.arxiv_1509_09202.tendsto_dist_smul_cofinite_of_forall_le`,
  `tendsto_dist_smul_cofinite_of_expansive`, `instMetrizableSpaceAlgebraicSubshift`,
  `instMetrizableSpaceAlgebraicPontryaginDual`,
  `isExpansiveAction_algebraicSubshift_of_compatible_metric`,
  `isExpansiveAction_algebraicPontryaginDual_of_compatible_metric`,
  `isExpansiveAction_algebraicSubshift`, `isExpansiveAction_algebraicPontryaginDual`,
  `homoclinicSubgroup`, `mem_homoclinicSubgroup_iff_tendsto_dist`
- `Papers.arxiv_1509_09202.exists_shadowing_patch_algebraicSubshift`,
  `exists_homoclinic_approx_algebraicSubshift`,
  `hasGroupSpecification_algebraicSubshift_of_compatible_metric`,
  `hasGroupSpecification_algebraicPontryaginDual_of_compatible_metric`,
  `hasGroupSpecification_algebraicSubshift`, `hasGroupSpecification_algebraicPontryaginDual`,
  `hasGroupSpecification_solenoid_int`

## Source correspondence

Corresponds to `arXiv:1509.09202v2`: Section 1, Theorem 1.2
(`hasGroupSpecification_algebraicSubshift`, `hasGroupSpecification_algebraicPontryaginDual`); and
Section 4 (`algebraicPontryaginDualHomeomorph`), Lemma 4.1 (`homomorphicCoding_surjective`),
Eqs. (10) and (12) (`exists_shadowing_patch_algebraicSubshift`), Lemma 4.2
(`tendsto_dist_smul_cofinite_of_expansive`, `exists_homoclinic_approx_algebraicSubshift`), and
Eqs. (13)–(16).

## Formalization notes

Minor typographical slips in the Section 4 proofs of `arXiv:1509.09202v2` are normalized: in the
proof of Lemma 4.1, $v = r_f(w)$ is printed as $v = r_f(v)$; in the tail bound for $W_2$ and
Eq. (10), $\sum_{t \in \Gamma \setminus W_2} |(f^{-1})_t| < \frac{\varepsilon_1}{2\|f\|_1}$ is
printed with $W_2^{-1}$, $\|(f^*)^{-1}\|_1$, and $f_t$; and Eqs. (13)–(14) swap $F_i^{-1}$,
$F_j^{-1}$ and write $\Gamma'$ for $\Gamma' \setminus \{e_\Gamma\}$.
-/

@[expose] public section

namespace Papers.arxiv_1509_09202
open Filter Finset Function
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Pontryagin duality identification -/

noncomputable section PontryaginDuality

private lemma homeomorphCircle_one_zero :
    AddCircle.homeomorphCircle one_ne_zero (0 : AddCircle (1 : ℝ)) = 1 := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

private lemma homeomorphCircle_one_add (x y : AddCircle (1 : ℝ)) :
    AddCircle.homeomorphCircle one_ne_zero (x + y) =
      AddCircle.homeomorphCircle one_ne_zero x * AddCircle.homeomorphCircle one_ne_zero y := by
  simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

private lemma homeomorphCircle_one_neg (x : AddCircle (1 : ℝ)) :
    AddCircle.homeomorphCircle one_ne_zero (-x) =
      (AddCircle.homeomorphCircle one_ne_zero x)⁻¹ := by
  simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_neg]

private lemma homeomorphCircle_one_sum {ι : Type*} (s : Finset ι) (g : ι → AddCircle (1 : ℝ)) :
    AddCircle.homeomorphCircle one_ne_zero (∑ i ∈ s, g i) =
      ∏ i ∈ s, AddCircle.homeomorphCircle one_ne_zero (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homeomorphCircle_one_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, homeomorphCircle_one_add, ih]

section Group
variable {Γ : Type*} [Group Γ]

private lemma single_one_mul_eq_sum (t : Γ) (f : MonoidAlgebra ℤ Γ) :
    MonoidAlgebra.single t (1 : ℤ) * f =
      ∑ s ∈ f.coeff.support, MonoidAlgebra.single (t * s) (f.coeff s) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  change MonoidAlgebra.single t (1 : ℤ) *
      ∑ s ∈ f.coeff.support, MonoidAlgebra.single s (f.coeff s) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [MonoidAlgebra.single_mul_single, one_mul]

private lemma dualToTorus_mem_algebraicSubshift (f : MonoidAlgebra ℤ Γ)
    (χ : AlgebraicPontryaginDual f) :
    (fun t : Γ ↦ (AddCircle.homeomorphCircle one_ne_zero).symm
      (χ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single t 1)))) ∈ AlgebraicSubshift f := by
  rw [mem_algebraicSubshift_iff]; ext t
  apply (AddCircle.homeomorphCircle one_ne_zero).injective
  rw [Pi.zero_apply, homeomorphCircle_one_zero, torusRightGroupRingHom_apply,
    homeomorphCircle_one_sum]
  have hmap : ∀ S : Finset Γ,
      (∏ s ∈ S, χ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single (t * s) (f.coeff s)))) =
        χ (DiscreteLeftQuotient.mk f
          (∑ s ∈ S, MonoidAlgebra.single (t * s) (f.coeff s))) := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert s S hs ih =>
      rw [Finset.prod_insert hs, Finset.sum_insert hs, DiscreteLeftQuotient.mk_add, map_mul, ih]
  have hprod : (∏ s ∈ f.coeff.support, AddCircle.homeomorphCircle one_ne_zero (f.coeff s •
      (AddCircle.homeomorphCircle one_ne_zero).symm
        (χ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single (t * s) 1))))) =
      χ (DiscreteLeftQuotient.mk f
        (∑ s ∈ f.coeff.support, MonoidAlgebra.single (t * s) (f.coeff s))) := by
    rw [← hmap]; refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
      ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply, ← map_zpow,
      ← DiscreteLeftQuotient.mk_zsmul]
    congr 2; ext u; simp [MonoidAlgebra.coeff_single]
  rw [hprod, ← single_one_mul_eq_sum, DiscreteLeftQuotient.mk_eq_one_iff.mpr
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))), map_one]

private lemma torusEval_vanish_of_mem_span {f : MonoidAlgebra ℤ Γ} (x : AlgebraicSubshift f) :
    ∀ a ∈ Ideal.span ({f} : Set (MonoidAlgebra ℤ Γ)),
      AddCircle.homeomorphCircle one_ne_zero (a.coeff.sum fun u c ↦ c • x.1 u) = 1 := by
  let ψ : MonoidAlgebra ℤ Γ →+ AddCircle (1 : ℝ) :=
    { toFun := fun a ↦ a.coeff.sum fun u c ↦ c • x.1 u
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ ↦
        Finsupp.sum_add_index' (fun _ ↦ zero_smul ℤ _) (fun _ _ _ ↦ add_zsmul _ _ _) }
  have hψ_single : ∀ (u : Γ) (c : ℤ), ψ (MonoidAlgebra.single u c) = c • x.1 u := fun u c ↦ by
    change (MonoidAlgebra.single u c).coeff.sum (fun s d ↦ d • x.1 s) = c • x.1 u
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_smul ℤ (x.1 u))]
  intro a ha; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  suffices hzero : ψ (r * f) = 0 by
    change AddCircle.homeomorphCircle one_ne_zero (ψ (r * f)) = 1
    rw [hzero, homeomorphCircle_one_zero]
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))),
      ih₂ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))), add_zero]
  | single t c =>
    have hs : MonoidAlgebra.single t c = c • MonoidAlgebra.single t (1 : ℤ) := by
      ext u; simp [MonoidAlgebra.coeff_single]
    rw [hs, smul_mul_assoc, map_zsmul, single_one_mul_eq_sum, map_sum,
      show (∑ s ∈ f.coeff.support, ψ (MonoidAlgebra.single (t * s) (f.coeff s))) =
        torusRightGroupRingHom f x.1 t from
        Finset.sum_congr rfl fun s _ ↦ hψ_single (t * s) (f.coeff s),
      mem_algebraicSubshift_iff.mp x.2, Pi.zero_apply, smul_zero]

/-- Bijection between the Pontryagin dual `AlgebraicPontryaginDual f` and `AlgebraicSubshift f`. -/
def algebraicPontryaginDualEquiv (f : MonoidAlgebra ℤ Γ) :
    AlgebraicPontryaginDual f ≃ AlgebraicSubshift f where
  toFun χ := ⟨fun t ↦ (AddCircle.homeomorphCircle one_ne_zero).symm
    (χ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single t 1))),
    by exact dualToTorus_mem_algebraicSubshift f χ⟩
  invFun x := mkAlgebraicPontryaginDual f
    { toFun := fun a ↦ AddCircle.homeomorphCircle one_ne_zero
        (a.toAdd.coeff.sum fun u c ↦ c • x.1 u)
      map_one' := by
        rw [toAdd_one]
        change AddCircle.homeomorphCircle one_ne_zero ((0 : MonoidAlgebra ℤ Γ).coeff.sum _) = 1
        rw [MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index, homeomorphCircle_one_zero]
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, MonoidAlgebra.coeff_add]
        have hsum : (a.toAdd.coeff + b.toAdd.coeff).sum (fun u c ↦ c • x.1 u) =
            (a.toAdd.coeff.sum fun u c ↦ c • x.1 u) + (b.toAdd.coeff.sum fun u c ↦ c • x.1 u) :=
          Finsupp.sum_add_index' (fun _ ↦ zero_smul ℤ _) (fun _ _ _ ↦ add_zsmul _ _ _)
        rw [hsum, homeomorphCircle_one_add] }
    (by exact torusEval_vanish_of_mem_span x)
  left_inv χ := algebraicPontryaginDual_ext_single fun s ↦ by
    change (mkAlgebraicPontryaginDual f _ _) (DiscreteLeftQuotient.mk f _) = _
    rw [mkAlgebraicPontryaginDual_mk]
    change AddCircle.homeomorphCircle one_ne_zero
      ((MonoidAlgebra.single s (1 : ℤ)).coeff.sum fun u c ↦ c • _) = _
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (h := fun _ c ↦ c • _) (zero_smul ℤ _),
      one_smul, Homeomorph.apply_symm_apply]
  right_inv x := Subtype.ext <| funext fun s ↦ by
    change (AddCircle.homeomorphCircle one_ne_zero).symm
      ((mkAlgebraicPontryaginDual f _ _) (DiscreteLeftQuotient.mk f _)) = x.1 s
    rw [mkAlgebraicPontryaginDual_mk]
    change (AddCircle.homeomorphCircle one_ne_zero).symm
      (AddCircle.homeomorphCircle one_ne_zero
        ((MonoidAlgebra.single s (1 : ℤ)).coeff.sum fun u c ↦ c • x.1 u)) = x.1 s
    rw [Homeomorph.symm_apply_apply, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (h := fun _ c ↦ c • x.1 _) (zero_smul ℤ _), one_smul]

/-- Topological homeomorphism identifying $X_f = \widehat{\mathbb{Z}\Gamma / \mathbb{Z}\Gamma f}$
(`AlgebraicPontryaginDual f`) with `{x ∈ (ℝ/ℤ)^Γ | r_f x = 0}` (`AlgebraicSubshift f`). -/
def algebraicPontryaginDualHomeomorph (f : MonoidAlgebra ℤ Γ) :
    AlgebraicPontryaginDual f ≃ₜ AlgebraicSubshift f :=
  Continuous.homeoOfEquivCompactToT2 (f := algebraicPontryaginDualEquiv f)
    (Continuous.subtype_mk (continuous_pi fun t ↦
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        (continuous_eval_const (F := DiscreteLeftQuotient f →ₜ* Circle)
          (DiscreteLeftQuotient.mk f (MonoidAlgebra.single t 1))))
      (fun χ ↦ (algebraicPontryaginDualEquiv f χ).2))

lemma algebraicPontryaginDualHomeomorph_def (f : MonoidAlgebra ℤ Γ)
    (χ : AlgebraicPontryaginDual f) :
    algebraicPontryaginDualHomeomorph f χ = algebraicPontryaginDualEquiv f χ := rfl

@[simp, grind =] lemma coe_algebraicPontryaginDualHomeomorph_apply (f : MonoidAlgebra ℤ Γ)
    (χ : AlgebraicPontryaginDual f) (t : Γ) :
    (algebraicPontryaginDualHomeomorph f χ).1 t =
      (AddCircle.homeomorphCircle one_ne_zero).symm
        (χ (DiscreteLeftQuotient.mk f (MonoidAlgebra.single t 1))) := rfl

@[simp, grind =] lemma algebraicPontryaginDualHomeomorph_symm_single (f : MonoidAlgebra ℤ Γ)
    (x : AlgebraicSubshift f) (t : Γ) :
    (algebraicPontryaginDualHomeomorph f).symm x
        (DiscreteLeftQuotient.mk f (MonoidAlgebra.single t 1)) =
      AddCircle.homeomorphCircle one_ne_zero (x.1 t) := by
  have h := congrArg (fun y : AlgebraicSubshift f ↦ y.1 t)
    ((algebraicPontryaginDualHomeomorph f).apply_symm_apply x)
  rw [coe_algebraicPontryaginDualHomeomorph_apply] at h
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.injective
    (h.trans ((Homeomorph.symm_apply_apply (AddCircle.homeomorphCircle one_ne_zero) _).symm))

@[simp, grind =] theorem algebraicPontryaginDualHomeomorph_one (f : MonoidAlgebra ℤ Γ) :
    algebraicPontryaginDualHomeomorph f 1 = 0 := by
  ext t; apply (AddCircle.homeomorphCircle one_ne_zero).injective
  rw [coe_algebraicPontryaginDualHomeomorph_apply, PontryaginDual.one_apply,
    Homeomorph.apply_symm_apply, ZeroMemClass.coe_zero, Pi.zero_apply, homeomorphCircle_one_zero]

/-- `algebraicPontryaginDualHomeomorph f` intertwines character multiplication with addition. -/
@[simp, grind =] theorem algebraicPontryaginDualHomeomorph_mul (f : MonoidAlgebra ℤ Γ)
    (χ₁ χ₂ : AlgebraicPontryaginDual f) :
    algebraicPontryaginDualHomeomorph f (χ₁ * χ₂) =
      algebraicPontryaginDualHomeomorph f χ₁ + algebraicPontryaginDualHomeomorph f χ₂ := by
  ext t; apply (AddCircle.homeomorphCircle one_ne_zero).injective
  change AddCircle.homeomorphCircle one_ne_zero
      ((algebraicPontryaginDualHomeomorph f (χ₁ * χ₂)).1 t) =
    AddCircle.homeomorphCircle one_ne_zero ((algebraicPontryaginDualHomeomorph f χ₁).1 t +
      (algebraicPontryaginDualHomeomorph f χ₂).1 t)
  simp only [coe_algebraicPontryaginDualHomeomorph_apply, PontryaginDual.mul_apply,
    homeomorphCircle_one_add, Homeomorph.apply_symm_apply]

@[simp, grind =] theorem algebraicPontryaginDualHomeomorph_inv (f : MonoidAlgebra ℤ Γ)
    (χ : AlgebraicPontryaginDual f) :
    algebraicPontryaginDualHomeomorph f χ⁻¹ = -algebraicPontryaginDualHomeomorph f χ := by
  ext t; apply (AddCircle.homeomorphCircle one_ne_zero).injective
  change AddCircle.homeomorphCircle one_ne_zero ((algebraicPontryaginDualHomeomorph f χ⁻¹).1 t) =
    AddCircle.homeomorphCircle one_ne_zero (-(algebraicPontryaginDualHomeomorph f χ).1 t)
  simp only [coe_algebraicPontryaginDualHomeomorph_apply, PontryaginDual.inv_apply,
    homeomorphCircle_one_neg, Homeomorph.apply_symm_apply]

/-- `algebraicPontryaginDualHomeomorph f` is $\Gamma$-equivariant for the left $\Gamma$-actions. -/
@[simp, grind =] theorem algebraicPontryaginDualHomeomorph_smul (f : MonoidAlgebra ℤ Γ) (s : Γ)
    (χ : AlgebraicPontryaginDual f) :
    algebraicPontryaginDualHomeomorph f (s • χ) = s • algebraicPontryaginDualHomeomorph f χ := by
  ext t; rw [coe_algebraicPontryaginDualHomeomorph_apply, smul_algebraicPontryaginDual_mk,
    MonoidAlgebra.single_mul_single, one_mul, coe_smul_algebraicSubshift_apply,
    coe_algebraicPontryaginDualHomeomorph_apply]

@[simp, grind =] theorem algebraicPontryaginDualHomeomorph_symm_smul (f : MonoidAlgebra ℤ Γ)
    (s : Γ) (x : AlgebraicSubshift f) :
    (algebraicPontryaginDualHomeomorph f).symm (s • x) =
      s • (algebraicPontryaginDualHomeomorph f).symm x :=
  (algebraicPontryaginDualHomeomorph f).injective <| by
    rw [Homeomorph.apply_symm_apply, algebraicPontryaginDualHomeomorph_smul,
      Homeomorph.apply_symm_apply]

end Group
end PontryaginDuality

/-! ### 2. Bounded integer sequences, right $\ell^1$-convolution, and homomorphic coding -/

noncomputable section HomomorphicCoding

/-- Additive subgroup of bounded integer configurations
$\{v : \Gamma \to \mathbb{Z} \mid \sup_{s \in \Gamma} |v_s| < \infty\}$. -/
def boundedIntSeqSubgroup (Γ : Type*) : AddSubgroup (Γ → ℤ) where
  carrier := {v : Γ → ℤ | BddAbove (Set.range fun s ↦ |(v s : ℝ)|)}
  zero_mem' := ⟨0, by rintro _ ⟨s, rfl⟩; simp⟩
  add_mem' := fun {u v} ⟨Cu, hCu⟩ ⟨Cv, hCv⟩ ↦ ⟨Cu + Cv, by
    rintro _ ⟨s, rfl⟩
    simp only [Pi.add_apply, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hCu ⟨s, rfl⟩) (hCv ⟨s, rfl⟩))⟩
  neg_mem' := fun {v} ⟨C, hC⟩ ↦ ⟨C, by
    rintro _ ⟨s, rfl⟩
    simpa only [Pi.neg_apply, Int.cast_neg, abs_neg] using hC ⟨s, rfl⟩⟩

lemma boundedIntSeqSubgroup_def (Γ : Type*) :
    (boundedIntSeqSubgroup Γ : Set (Γ → ℤ)) =
      {v : Γ → ℤ | BddAbove (Set.range fun s ↦ |(v s : ℝ)|)} := rfl

@[simp, grind =] lemma mem_boundedIntSeqSubgroup_iff {Γ : Type*} {v : Γ → ℤ} :
    v ∈ boundedIntSeqSubgroup Γ ↔ BddAbove (Set.range fun s ↦ |(v s : ℝ)|) := Iff.rfl

/-- Space $\ell^\infty(\Gamma, \mathbb{Z})$ of bounded integer-valued configurations on $\Gamma$. -/
abbrev BoundedIntSeq (Γ : Type*) : Type _ := boundedIntSeqSubgroup Γ

namespace BoundedIntSeq

/-- Left shift action $(s \cdot v)_t = v_{s^{-1} t}$ of a group $\Gamma$ on `BoundedIntSeq Γ`. -/
instance instDistribMulAction {Γ : Type*} [Group Γ] : DistribMulAction Γ (BoundedIntSeq Γ) where
  smul s v := ⟨fun t ↦ v.1 (s⁻¹ * t), by
    obtain ⟨C, hC⟩ := v.2; exact ⟨C, by rintro _ ⟨t, rfl⟩; exact hC ⟨s⁻¹ * t, rfl⟩⟩⟩
  one_smul v := Subtype.ext <| funext fun t ↦ by change v.1 (1⁻¹ * t) = v.1 t; rw [inv_one, one_mul]
  mul_smul s₁ s₂ v := Subtype.ext <| funext fun t ↦ by
    change v.1 ((s₁ * s₂)⁻¹ * t) = v.1 (s₂⁻¹ * (s₁⁻¹ * t)); rw [mul_inv_rev, mul_assoc]
  smul_zero _ := Subtype.ext rfl
  smul_add _ _ _ := Subtype.ext rfl

@[simp, grind =] lemma coe_smul_apply {Γ : Type*} [Group Γ] (s : Γ) (v : BoundedIntSeq Γ)
    (t : Γ) : (s • v).1 t = v.1 (s⁻¹ * t) := rfl

/-- Supremum norm $\|v\|_\infty = \sup_{s \in \Gamma} |v_s|$ on `BoundedIntSeq Γ`. -/
def supNorm {Γ : Type*} (v : BoundedIntSeq Γ) : ℝ := ⨆ s : Γ, |(v.1 s : ℝ)|

lemma supNorm_def {Γ : Type*} (v : BoundedIntSeq Γ) : supNorm v = ⨆ s : Γ, |(v.1 s : ℝ)| := rfl

theorem abs_coe_le_supNorm {Γ : Type*} (v : BoundedIntSeq Γ) (s : Γ) :
    |(v.1 s : ℝ)| ≤ supNorm v := le_ciSup v.2 s

/-- Nonnegativity of `BoundedIntSeq.supNorm` on a nonempty index type $\Gamma$. -/
theorem supNorm_nonneg {Γ : Type*} [Nonempty Γ] (v : BoundedIntSeq Γ) : 0 ≤ supNorm v :=
  let ⟨s⟩ := ‹Nonempty Γ›; (abs_nonneg _).trans (abs_coe_le_supNorm v s)

/-- Upper-bound characterization of `BoundedIntSeq.supNorm` on a nonempty index type $\Gamma$. -/
theorem supNorm_le_iff {Γ : Type*} [Nonempty Γ] {v : BoundedIntSeq Γ} {C : ℝ} :
    supNorm v ≤ C ↔ ∀ s : Γ, |(v.1 s : ℝ)| ≤ C := ciSup_le_iff v.2

@[simp, grind =] theorem supNorm_smul {Γ : Type*} [Group Γ] (s : Γ) (v : BoundedIntSeq Γ) :
    supNorm (s • v) = supNorm v :=
  (Equiv.mulLeft s⁻¹).iSup_congr fun _ ↦ rfl

/-- Canonical additive group embedding $\ell^\infty(\Gamma, \mathbb{Z}) \to
\ell^\infty(\Gamma, \mathbb{R})$. -/
def toLpInfty {Γ : Type*} : BoundedIntSeq Γ →+ lp (fun _ : Γ ↦ ℝ) ∞ where
  toFun v := ⟨fun s ↦ (v.1 s : ℝ), memℓp_infty (by
    obtain ⟨C, hC⟩ := v.2
    exact ⟨C, by rintro _ ⟨s, rfl⟩; simpa only [Real.norm_eq_abs] using hC ⟨s, rfl⟩⟩)⟩
  map_zero' := by ext s; simp
  map_add' x y := by
    ext s; change ((x + y : BoundedIntSeq Γ).1 s : ℝ) = (x.1 s : ℝ) + (y.1 s : ℝ)
    simp [AddSubgroup.coe_add, Int.cast_add]

lemma toLpInfty_def {Γ : Type*} (v : BoundedIntSeq Γ) (s : Γ) : toLpInfty v s = (v.1 s : ℝ) := rfl

@[simp, grind =] lemma toLpInfty_apply {Γ : Type*} (v : BoundedIntSeq Γ) (s : Γ) :
    toLpInfty v s = (v.1 s : ℝ) := rfl

@[simp, grind =] theorem norm_toLpInfty {Γ : Type*} (v : BoundedIntSeq Γ) :
    ‖toLpInfty v‖ = supNorm v := by
  rw [lp.norm_eq_ciSup, supNorm_def]; simp only [toLpInfty_apply, Real.norm_eq_abs]

end BoundedIntSeq

/-- Coordinatewise projection
$P : \ell^\infty(\Gamma, \mathbb{R}) \to (\mathbb{R}/\mathbb{Z})^\Gamma$. -/
def projTorus {Γ : Type*} : lp (fun _ : Γ ↦ ℝ) ∞ →+ (Γ → AddCircle (1 : ℝ)) where
  toFun w t := (w t : AddCircle (1 : ℝ))
  map_zero' := by ext t; simp
  map_add' _ _ := by ext t; simp

lemma projTorus_def {Γ : Type*} (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    projTorus w t = (w t : AddCircle (1 : ℝ)) := rfl

@[simp, grind =] lemma projTorus_apply {Γ : Type*} (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    projTorus w t = (w t : AddCircle (1 : ℝ)) := rfl

@[simp, grind =] theorem projTorus_toLpInfty {Γ : Type*} (v : BoundedIntSeq Γ) :
    projTorus v.toLpInfty = 0 := by
  ext t; rw [projTorus_apply, BoundedIntSeq.toLpInfty_apply, Pi.zero_apply,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨v.1 t, by simp⟩

private lemma dist_projTorus_apply_le {Γ : Type*} (w₁ w₂ : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    dist (projTorus w₁ t) (projTorus w₂ t) ≤ |w₁ t - w₂ t| := by
  rw [dist_eq_norm, projTorus_apply, projTorus_apply, ← QuotientAddGroup.mk_sub,
    UnitAddCircle.norm_eq]
  simpa using round_le (w₁ t - w₂ t) 0

private def torusRep (z : AddCircle (1 : ℝ)) : ℝ :=
  (QuotientAddGroup.equivIcoMod zero_lt_one (-1 / 2 : ℝ) z).1

private lemma abs_torusRep_le_half (z : AddCircle (1 : ℝ)) : |torusRep z| ≤ 1 / 2 := by
  have hmem := Set.mem_Ico.mp (QuotientAddGroup.equivIcoMod zero_lt_one (-1 / 2 : ℝ) z).2
  change |((QuotientAddGroup.equivIcoMod zero_lt_one (-1 / 2 : ℝ) z).1)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma abs_torusRep_eq_norm (z : AddCircle (1 : ℝ)) : |torusRep z| = ‖z‖ := by
  have hcoe := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
    (by simpa only [abs_one] using abs_torusRep_le_half z)
  have hleft : ((torusRep z : ℝ) : AddCircle (1 : ℝ)) = z :=
    (QuotientAddGroup.equivIcoMod zero_lt_one (-1 / 2 : ℝ)).left_inv z
  rwa [hleft, eq_comm] at hcoe

private def torusLiftLpInfty {Γ : Type*} (x : Γ → AddCircle (1 : ℝ)) : lp (fun _ : Γ ↦ ℝ) ∞ :=
  ⟨fun s ↦ torusRep (x s), memℓp_infty ⟨1 / 2, by
    rintro _ ⟨s, rfl⟩; simpa only [Real.norm_eq_abs] using abs_torusRep_le_half (x s)⟩⟩

private lemma torusLiftLpInfty_apply {Γ : Type*} (x : Γ → AddCircle (1 : ℝ)) (s : Γ) :
    torusLiftLpInfty x s = torusRep (x s) := rfl

private lemma projTorus_torusLiftLpInfty {Γ : Type*} (x : Γ → AddCircle (1 : ℝ)) :
    projTorus (torusLiftLpInfty x) = x :=
  funext fun s ↦ (QuotientAddGroup.equivIcoMod zero_lt_one (-1 / 2 : ℝ)).left_inv (x s)

private lemma norm_torusLiftLpInfty_le {Γ : Type*} (x : Γ → AddCircle (1 : ℝ)) :
    ‖torusLiftLpInfty x‖ ≤ 1 / 2 :=
  lp.norm_le_of_forall_le (by positivity) fun s ↦ by
    simpa only [torusLiftLpInfty_apply, Real.norm_eq_abs] using abs_torusRep_le_half (x s)

section GroupConv

variable {Γ : Type*} [Group Γ]

/-- Left shift linear isometric automorphism $(l^s w)_t = w_{s^{-1} t}$ on
`lp (fun _ : Γ ↦ ℝ) ∞`. -/
def lpInftyLeftShift (s : Γ) : lp (fun _ : Γ ↦ ℝ) ∞ ≃ₗᵢ[ℝ] lp (fun _ : Γ ↦ ℝ) ∞ where
  toFun w := ⟨fun t ↦ w (s⁻¹ * t), by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp (lp.memℓp w)
    exact memℓp_infty ⟨C, by rintro _ ⟨t, rfl⟩; exact hC ⟨s⁻¹ * t, rfl⟩⟩⟩
  invFun w := ⟨fun t ↦ w (s * t), by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp (lp.memℓp w)
    exact memℓp_infty ⟨C, by rintro _ ⟨t, rfl⟩; exact hC ⟨s * t, rfl⟩⟩⟩
  left_inv _ := by ext t; simp
  right_inv _ := by ext t; simp
  map_add' _ _ := by ext t; rfl
  map_smul' _ _ := by ext t; rfl
  norm_map' _ := by
    rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
    exact (Equiv.mulLeft s⁻¹).iSup_congr fun _ ↦ rfl

lemma lpInftyLeftShift_def (s : Γ) (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    lpInftyLeftShift s w t = w (s⁻¹ * t) := rfl

@[simp, grind =] lemma lpInftyLeftShift_apply (s : Γ) (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    lpInftyLeftShift s w t = w (s⁻¹ * t) := rfl

@[simp, grind =] lemma toLpInfty_smul (s : Γ) (v : BoundedIntSeq Γ) :
    BoundedIntSeq.toLpInfty (s • v) = lpInftyLeftShift s (BoundedIntSeq.toLpInfty v) := by
  ext t; rfl

/-- `projTorus` commutes with left $\Gamma$-shifts. -/
theorem projTorus_lpInftyLeftShift (s : Γ) (w : lp (fun _ : Γ ↦ ℝ) ∞) :
    projTorus (lpInftyLeftShift s w) = torusLeftShift s (projTorus w) := by
  ext t; rfl

private lemma summable_norm_rightConvLpInfty (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) : Summable fun s : Γ ↦ ‖h.ofConv s * w (t * s)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero w (t * s))
      (norm_nonneg _))
    ((DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv h).mul_right ‖w‖)

private lemma summable_rightConvLpInfty (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) : Summable fun s : Γ ↦ h.ofConv s * w (t * s) :=
  (summable_norm_rightConvLpInfty h w t).of_norm

lemma norm_tsum_rightConvLpInfty_le (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) : ‖∑' s : Γ, h.ofConv s * w (t * s)‖ ≤ ‖h‖ * ‖w‖ := by
  calc ‖∑' s : Γ, h.ofConv s * w (t * s)‖
      ≤ ∑' s : Γ, ‖h.ofConv s‖ * ‖w‖ :=
        (norm_tsum_le_tsum_norm (summable_norm_rightConvLpInfty h w t)).trans <|
          (summable_norm_rightConvLpInfty h w t).tsum_le_tsum (fun s ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero w (t * s))
              (norm_nonneg _))
            ((DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv h).mul_right ‖w‖)
    _ = ‖h‖ * ‖w‖ := by
        rw [tsum_mul_right, DiscreteConvolution.MonoidLpOneAlgebra.tsum_norm_ofConv]

/-- Bounded right $\ell^1$-convolution operator $(r_h w)_t = \sum_{s \in \Gamma} h_s w_{t s}$ on
`lp (fun _ : Γ ↦ ℝ) ∞`. -/
def rightConvLpInfty (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ) :
    lp (fun _ : Γ ↦ ℝ) ∞ →L[ℝ] lp (fun _ : Γ ↦ ℝ) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun t ↦ ∑' s : Γ, h.ofConv s * w (t * s),
        memℓp_infty ⟨‖h‖ * ‖w‖, by rintro _ ⟨t, rfl⟩; exact norm_tsum_rightConvLpInfty_le h w t⟩⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext <| funext fun t ↦ by
        simpa only [lp.coeFn_add, Pi.add_apply, mul_add] using
          (summable_rightConvLpInfty h w₁ t).tsum_add (summable_rightConvLpInfty h w₂ t)
      map_smul' := fun c w ↦ Subtype.ext <| funext fun t ↦ by
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
          using (summable_rightConvLpInfty h w t).tsum_mul_left c }
    ‖h‖ fun w ↦ lp.norm_le_of_forall_le (by positivity) (norm_tsum_rightConvLpInfty_le h w)

lemma rightConvLpInfty_def (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    rightConvLpInfty h w t = ∑' s : Γ, h.ofConv s * w (t * s) := rfl

@[simp, grind =] lemma rightConvLpInfty_apply (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    rightConvLpInfty h w t = ∑' s : Γ, h.ofConv s * w (t * s) := rfl

/-- Submultiplicative norm bound `‖rightConvLpInfty h w‖ ≤ ‖h‖ * ‖w‖`. -/
theorem norm_rightConvLpInfty_apply_le (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) : ‖rightConvLpInfty h w‖ ≤ ‖h‖ * ‖w‖ :=
  lp.norm_le_of_forall_le (by positivity) (norm_tsum_rightConvLpInfty_le h w)

/-- Operator-norm bound `‖rightConvLpInfty h‖ ≤ ‖h‖`. -/
theorem norm_rightConvLpInfty_le (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ) :
    ‖rightConvLpInfty h‖ ≤ ‖h‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) (norm_rightConvLpInfty_apply_le h)

/-- Right convolution by `1 : MonoidLpOneAlgebra ℝ Γ` is the identity on `lp (fun _ : Γ ↦ ℝ) ∞`. -/
@[simp, grind =] theorem rightConvLpInfty_one (w : lp (fun _ : Γ ↦ ℝ) ∞) :
    rightConvLpInfty 1 w = w := by
  ext t; rw [rightConvLpInfty_apply, tsum_eq_single 1]
  · rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_one_one, one_mul, mul_one]
  · intro s hs; rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_one_of_ne hs, zero_mul]

/-- Associativity of right $\ell^1$-convolution:
`rightConvLpInfty (g * h) w = rightConvLpInfty g (rightConvLpInfty h w)`. -/
theorem rightConvLpInfty_mul (g h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) :
    rightConvLpInfty (g * h) w = rightConvLpInfty g (rightConvLpInfty h w) := by
  ext t
  let F : Γ × Γ → ℝ := fun p ↦ g.ofConv p.1 * h.ofConv p.2 * w (t * (p.1 * p.2))
  have hgh : Summable fun p : Γ × Γ ↦ ‖g.ofConv p.1‖ * ‖h.ofConv p.2‖ :=
    (DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv g).mul_of_nonneg
      (DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv h)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hF : Summable F := Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero w (t * (p.1 * p.2))) (by positivity))
    (hgh.mul_right ‖w‖)
  have hL : (∑' p : Γ × Γ, F p) = rightConvLpInfty (g * h) w t := by
    rw [rightConvLpInfty_apply]
    refine (hF.hasSum.tsum_fiberwise (fun p : Γ × Γ ↦ p.1 * p.2)).tsum_eq.symm.trans
      (tsum_congr fun m ↦ ?_)
    rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_mul_apply,
      ← (DiscreteConvolution.MonoidLpOneAlgebra.summable_ofConv_mul_fiber g h m).tsum_mul_right]
    exact tsum_congr fun p ↦ by dsimp only [F]; rw [show (p : Γ × Γ).1 * (p : Γ × Γ).2 = m from p.2]
  have hR : (∑' p : Γ × Γ, F p) = rightConvLpInfty g (rightConvLpInfty h w) t := by
    rw [hF.tsum_prod, rightConvLpInfty_apply]
    refine tsum_congr fun u ↦ ?_
    rw [rightConvLpInfty_apply, ← (summable_rightConvLpInfty h w (t * u)).tsum_mul_left]
    exact tsum_congr fun v ↦ by simp only [F, mul_assoc]
  exact hL.symm.trans hR

/-- Right $\ell^1$-convolution commutes with left $\Gamma$-shifts on `lp (fun _ : Γ ↦ ℝ) ∞`. -/
theorem rightConvLpInfty_lpInftyLeftShift (h : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ) (s : Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) :
    rightConvLpInfty h (lpInftyLeftShift s w) = lpInftyLeftShift s (rightConvLpInfty h w) := by
  ext t; simp only [rightConvLpInfty_apply, lpInftyLeftShift_apply, mul_assoc]

/-- Finite-sum formula for right convolution by `intGroupRingToLpOne f`. -/
theorem rightConvLpInfty_intGroupRingToLpOne_apply (f : MonoidAlgebra ℤ Γ)
    (w : lp (fun _ : Γ ↦ ℝ) ∞) (t : Γ) :
    rightConvLpInfty (intGroupRingToLpOne f) w t =
      ∑ s ∈ f.coeff.support, (f.coeff s : ℝ) * w (t * s) := by
  rw [rightConvLpInfty_apply]
  simp_rw [ofConv_intGroupRingToLpOne]
  exact tsum_eq_sum fun s hs ↦ by rw [Finsupp.notMem_support_iff.mp hs, Int.cast_zero, zero_mul]

/-- `projTorus` intertwines right convolution by `intGroupRingToLpOne f` with
`torusRightGroupRingHom f`. -/
theorem torusRightGroupRingHom_projTorus (f : MonoidAlgebra ℤ Γ) (w : lp (fun _ : Γ ↦ ℝ) ∞) :
    torusRightGroupRingHom f (projTorus w) =
      projTorus (rightConvLpInfty (intGroupRingToLpOne f) w) := by
  ext t
  rw [torusRightGroupRingHom_apply, projTorus_apply, rightConvLpInfty_intGroupRingToLpOne_apply]
  change ∑ s ∈ f.coeff.support, f.coeff s • projTorus w (t * s) =
    ↑(∑ s ∈ f.coeff.support, (f.coeff s : ℝ) * w (t * s))
  rw [QuotientAddGroup.mk_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [projTorus_apply, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]

private lemma exists_finset_tail_lt (g : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ) {η : ℝ}
    (hη : 0 < η) :
    ∃ W₂ : Finset Γ, 1 ∈ W₂ ∧ ‖g‖ - (∑ t ∈ W₂, ‖g.ofConv t‖) ≤ η := by
  classical
  obtain ⟨S₀, hS₀⟩ := Filter.mem_atTop_sets.mp
    ((Metric.tendsto_nhds.mp (DiscreteConvolution.MonoidLpOneAlgebra.hasSum_norm g)) η hη)
  refine ⟨insert 1 S₀, Finset.mem_insert_self 1 S₀, ?_⟩
  have hdist : dist (∑ b ∈ insert 1 S₀, ‖g.ofConv b‖) ‖g‖ < η :=
    hS₀ (insert 1 S₀) (Finset.subset_insert 1 S₀)
  rw [Real.dist_eq, abs_lt] at hdist; linarith

private lemma abs_rightConvLpInfty_sub_le_of_eq_on_mul
    (g : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ) {W₂ : Finset Γ} {η : ℝ}
    (htail : ‖g‖ - (∑ t ∈ W₂, ‖g.ofConv t‖) ≤ η) (u₁ u₂ : lp (fun _ : Γ ↦ ℝ) ∞) (s : Γ)
    (heq : ∀ t ∈ W₂, u₁ (s * t) = u₂ (s * t)) :
    |rightConvLpInfty g u₁ s - rightConvLpInfty g u₂ s| ≤ η * (‖u₁‖ + ‖u₂‖) := by
  classical
  let d : lp (fun _ : Γ ↦ ℝ) ∞ := u₁ - u₂
  have hsub : rightConvLpInfty g u₁ s - rightConvLpInfty g u₂ s = rightConvLpInfty g d s := by
    rw [← Pi.sub_apply, ← lp.coeFn_sub, ← map_sub]
  rw [hsub, rightConvLpInfty_apply, ← Real.norm_eq_abs]
  have h_out : Summable fun t : Γ ↦ if t ∈ W₂ then (0 : ℝ) else ‖g.ofConv t‖ :=
    Summable.of_nonneg_of_le (fun t ↦ by by_cases ht : t ∈ W₂ <;> simp [ht])
      (fun t ↦ by by_cases ht : t ∈ W₂ <;> simp [ht])
      (DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv g)
  have h_in : HasSum (fun t : Γ ↦ if t ∈ W₂ then ‖g.ofConv t‖ else 0)
      (∑ t ∈ W₂, ‖g.ofConv t‖) := by
    have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional Γ)
      (f := fun t ↦ if t ∈ W₂ then ‖g.ofConv t‖ else 0) (s := W₂) fun _ ht ↦ ite_eq_right ht
    rwa [Finset.sum_congr rfl fun _ ht ↦ ite_eq_left ht] at h1
  have hR_eq : (∑' t : Γ, if t ∈ W₂ then (0 : ℝ) else ‖g.ofConv t‖) =
      ‖g‖ - ∑ t ∈ W₂, ‖g.ofConv t‖ := by
    have hadd := h_in.add h_out.hasSum
    rw [show (fun t : Γ ↦ (if t ∈ W₂ then ‖g.ofConv t‖ else 0) +
        (if t ∈ W₂ then 0 else ‖g.ofConv t‖)) = fun t ↦ ‖g.ofConv t‖ by
      ext t; split_ifs <;> simp] at hadd
    linarith [hadd.unique (DiscreteConvolution.MonoidLpOneAlgebra.hasSum_norm g)]
  have hR_nonneg : 0 ≤ ∑' t : Γ, if t ∈ W₂ then (0 : ℝ) else ‖g.ofConv t‖ :=
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  calc ‖∑' t : Γ, g.ofConv t * d (s * t)‖
      ≤ ∑' t : Γ, ‖g.ofConv t * d (s * t)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_rightConvLpInfty g d s)
    _ ≤ ∑' t : Γ, (if t ∈ W₂ then (0 : ℝ) else ‖g.ofConv t‖) * ‖d‖ :=
        (summable_norm_rightConvLpInfty g d s).tsum_le_tsum (fun t ↦ by
          by_cases ht : t ∈ W₂
          · simp [ht, d, heq t ht]
          · rw [ite_eq_right ht, norm_mul]
            exact mul_le_mul_of_nonneg_left
              (lp.norm_apply_le_norm ENNReal.top_ne_zero d (s * t)) (norm_nonneg _))
          (h_out.mul_right ‖d‖)
    _ = (∑' t : Γ, if t ∈ W₂ then (0 : ℝ) else ‖g.ofConv t‖) * ‖d‖ := tsum_mul_right
    _ ≤ η * (‖u₁‖ + ‖u₂‖) :=
        mul_le_mul (hR_eq.trans_le htail) (norm_sub_le u₁ u₂) (norm_nonneg d) (by linarith)

private lemma homomorphicCoding_mem {f : MonoidAlgebra ℤ Γ} (hf : IsUnit (intGroupRingToLpOne f))
    (v : BoundedIntSeq Γ) :
    projTorus (rightConvLpInfty (↑hf.unit⁻¹) v.toLpInfty) ∈ AlgebraicSubshift f := by
  rw [mem_algebraicSubshift_iff, torusRightGroupRingHom_projTorus, ← rightConvLpInfty_mul,
    IsUnit.mul_val_inv hf, rightConvLpInfty_one, projTorus_toLpInfty]

/-- Homomorphic coding $\xi = P \circ r_{f^{-1}} : \ell^\infty(\Gamma, \mathbb{Z}) \to X_f$
associated to `f : MonoidAlgebra ℤ Γ` invertible in $\ell^1(\Gamma, \mathbb{R})$. -/
def homomorphicCoding {f : MonoidAlgebra ℤ Γ} (hf : IsUnit (intGroupRingToLpOne f)) :
    BoundedIntSeq Γ →+ AlgebraicSubshift f where
  toFun v := ⟨projTorus (rightConvLpInfty (↑hf.unit⁻¹) v.toLpInfty),
    by exact homomorphicCoding_mem hf v⟩
  map_zero' := by ext t; simp
  map_add' _ _ := by ext t; simp [map_add]

lemma homomorphicCoding_def {f : MonoidAlgebra ℤ Γ} (hf : IsUnit (intGroupRingToLpOne f))
    (v : BoundedIntSeq Γ) :
    (homomorphicCoding hf v).1 = projTorus (rightConvLpInfty (↑hf.unit⁻¹) v.toLpInfty) := rfl

@[simp, grind =] lemma coe_homomorphicCoding {f : MonoidAlgebra ℤ Γ}
    (hf : IsUnit (intGroupRingToLpOne f)) (v : BoundedIntSeq Γ) :
    (homomorphicCoding hf v).1 = projTorus (rightConvLpInfty (↑hf.unit⁻¹) v.toLpInfty) := rfl

/-- `homomorphicCoding hf` is $\Gamma$-equivariant for the left $\Gamma$-shift actions. -/
@[simp, grind =] theorem homomorphicCoding_smul {f : MonoidAlgebra ℤ Γ}
    (hf : IsUnit (intGroupRingToLpOne f)) (s : Γ) (v : BoundedIntSeq Γ) :
    homomorphicCoding hf (s • v) = s • homomorphicCoding hf v := by
  apply Subtype.ext
  rw [coe_homomorphicCoding, toLpInfty_smul, rightConvLpInfty_lpInftyLeftShift,
    projTorus_lpInftyLeftShift, coe_smul_algebraicSubshift, coe_homomorphicCoding]

private lemma round_rightConv_torusLift {f : MonoidAlgebra ℤ Γ} (x : AlgebraicSubshift f) (s : Γ) :
    (round (rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) s) : ℝ) =
      rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) s := by
  have hproj : projTorus (rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1)) = 0 := by
    rw [← torusRightGroupRingHom_projTorus, projTorus_torusLiftLpInfty]
    exact mem_algebraicSubshift_iff.mp x.2
  have hs0 : (rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) s :
      AddCircle (1 : ℝ)) = 0 := congrFun hproj s
  have hnorm0 : ‖(rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) s :
      AddCircle (1 : ℝ))‖ = 0 := by rw [hs0, norm_zero]
  rw [UnitAddCircle.norm_eq, abs_eq_zero, sub_eq_zero] at hnorm0; exact hnorm0.symm

private def canonicalIntLift {f : MonoidAlgebra ℤ Γ} (x : AlgebraicSubshift f) : BoundedIntSeq Γ :=
  ⟨fun s ↦ round (rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) s),
    ⟨‖intGroupRingToLpOne f‖ / 2, by
      rintro _ ⟨s, rfl⟩
      change |(round (rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) s) : ℝ)| ≤ _
      rw [round_rightConv_torusLift x s, ← Real.norm_eq_abs]
      exact ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ s).trans
        (norm_rightConvLpInfty_apply_le _ _)).trans ((mul_le_mul_of_nonneg_left
          (norm_torusLiftLpInfty_le x.1) (norm_nonneg _)).trans_eq (by ring))⟩⟩

private lemma toLpInfty_canonicalIntLift {f : MonoidAlgebra ℤ Γ} (x : AlgebraicSubshift f) :
    (canonicalIntLift x).toLpInfty =
      rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) := by
  ext s; exact round_rightConv_torusLift x s

private lemma supNorm_canonicalIntLift_le {f : MonoidAlgebra ℤ Γ} (x : AlgebraicSubshift f) :
    BoundedIntSeq.supNorm (canonicalIntLift x) ≤ ‖intGroupRingToLpOne f‖ / 2 :=
  ciSup_le fun s ↦ by
    change |(round (rightConvLpInfty (intGroupRingToLpOne f) (torusLiftLpInfty x.1) s) : ℝ)| ≤ _
    rw [round_rightConv_torusLift x s, ← Real.norm_eq_abs]
    exact ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ s).trans
      (norm_rightConvLpInfty_apply_le _ _)).trans ((mul_le_mul_of_nonneg_left
        (norm_torusLiftLpInfty_le x.1) (norm_nonneg _)).trans_eq (by ring))

private lemma homomorphicCoding_canonicalIntLift {f : MonoidAlgebra ℤ Γ}
    (hf : IsUnit (intGroupRingToLpOne f)) (x : AlgebraicSubshift f) :
    homomorphicCoding hf (canonicalIntLift x) = x := by
  apply Subtype.ext
  rw [coe_homomorphicCoding, toLpInfty_canonicalIntLift, ← rightConvLpInfty_mul,
    IsUnit.val_inv_mul hf, rightConvLpInfty_one, projTorus_torusLiftLpInfty]

/-- Every configuration `x : AlgebraicSubshift f` lifts along `homomorphicCoding hf` to a bounded
integer sequence `v : BoundedIntSeq Γ` with `BoundedIntSeq.supNorm v ≤ ‖intGroupRingToLpOne f‖ / 2`.
-/
theorem exists_boundedIntSeq_homomorphicCoding_eq {f : MonoidAlgebra ℤ Γ}
    (hf : IsUnit (intGroupRingToLpOne f)) (x : AlgebraicSubshift f) :
    ∃ v : BoundedIntSeq Γ,
      homomorphicCoding hf v = x ∧ BoundedIntSeq.supNorm v ≤ ‖intGroupRingToLpOne f‖ / 2 :=
  ⟨canonicalIntLift x, homomorphicCoding_canonicalIntLift hf x, supNorm_canonicalIntLift_le x⟩

/-- Surjectivity of `homomorphicCoding hf` onto `AlgebraicSubshift f`. -/
theorem homomorphicCoding_surjective {f : MonoidAlgebra ℤ Γ}
    (hf : IsUnit (intGroupRingToLpOne f)) :
    Function.Surjective (homomorphicCoding hf) :=
  fun x ↦ ⟨canonicalIntLift x, homomorphicCoding_canonicalIntLift hf x⟩

end GroupConv
end HomomorphicCoding

/-! ### 3. Expansiveness, metrizability, and the homoclinic subgroup -/

noncomputable section ExpansivenessAndHomoclinic

/-- If a continuous $\Gamma$-action on a compact metric space $X$ has expansive constant `d` and two
points `x, y : X` satisfy `dist (s • x) (s • y) ≤ d` for all but finitely many `s : Γ`, then
`dist (s • x) (s • y) → 0` along `Filter.cofinite`. -/
theorem tendsto_dist_smul_cofinite_of_forall_le {Γ X : Type*} [Group Γ]
    [MetricSpace X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X] {d : ℝ}
    (hexp : ∀ x y : X, (∀ s : Γ, dist (s • x) (s • y) ≤ d) → x = y)
    {x y : X} (hfin : ∀ᶠ s : Γ in Filter.cofinite, dist (s • x) (s • y) ≤ d) :
    Filter.Tendsto (fun s : Γ ↦ dist (s • x) (s • y)) Filter.cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  by_contra hinf
  have hS : Set.Infinite {s : Γ | ε ≤ dist (s • x) (s • y)} :=
    Set.Infinite.mono (fun s hs ↦ by
      have hs' : ¬dist (dist (s • x) (s • y)) 0 < ε := hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hs'
      exact not_lt.mp hs') hinf
  let g : ℕ ↪ {s : Γ | ε ≤ dist (s • x) (s • y)} := Set.Infinite.natEmbedding _ hS
  obtain ⟨⟨x', y'⟩, φ, hφ_mono, hφ_lim⟩ :=
    CompactSpace.tendsto_subseq (fun n : ℕ ↦ ((g n).1 • x, (g n).1 • y))
  have hge : ε ≤ dist x' y' :=
    ge_of_tendsto (continuous_dist.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun k ↦ (g (φ k)).2)
  have hne : x' ≠ y' := fun heq ↦ by rw [heq, dist_self] at hge; linarith
  refine hne (hexp x' y' fun t ↦ ?_)
  have hinj : Injective (fun k : ℕ ↦ t * (g (φ k)).1) := fun _ _ hk ↦
    hφ_mono.injective (g.injective (Subtype.ext (mul_left_cancel hk)))
  have htcof : Tendsto (fun k : ℕ ↦ t * (g (φ k)).1) atTop Filter.cofinite :=
    Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
  have hlim_t : Tendsto (fun k ↦ dist (t • ((g (φ k)).1 • x)) (t • ((g (φ k)).1 • y)))
      atTop (𝓝 (dist (t • x') (t • y'))) :=
    (continuous_dist.comp
      (((continuous_const_smul t).comp continuous_fst).prodMk
        ((continuous_const_smul t).comp continuous_snd))).continuousAt.tendsto.comp hφ_lim
  have hfin' : ∀ᶠ k in atTop, dist (t • ((g (φ k)).1 • x)) (t • ((g (φ k)).1 • y)) ≤ d := by
    filter_upwards [htcof.eventually hfin] with k hk
    simpa only [← mul_smul] using hk
  exact le_of_tendsto hlim_t hfin'

/-- Sup-form of cofinite decay for expansive continuous $\Gamma$-actions on compact metric spaces:
if `d > 0` satisfies `(⨆ s : Γ, dist (s • x) (s • y)) ≤ d → x = y`, then `dist (s • x) (s • y) ≤ d`
cofinitely implies `dist (s • x) (s • y) → 0` along `Filter.cofinite`. -/
theorem tendsto_dist_smul_cofinite_of_expansive {Γ X : Type*} [Group Γ]
    [MetricSpace X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    {d : ℝ} (hd : 0 < d)
    (hexp : ∀ x y : X, (⨆ s : Γ, dist (s • x) (s • y)) ≤ d → x = y)
    {x y : X} (hfin : ∀ᶠ s : Γ in Filter.cofinite, dist (s • x) (s • y) ≤ d) :
    Filter.Tendsto (fun s : Γ ↦ dist (s • x) (s • y)) Filter.cofinite (𝓝 0) :=
  tendsto_dist_smul_cofinite_of_forall_le
    (fun a b hab ↦ hexp a b (Real.iSup_le hab hd.le)) hfin

/-- Metrizability of `AlgebraicSubshift f` over a countable group $\Gamma$. -/
instance instMetrizableSpaceAlgebraicSubshift {Γ : Type*} [Group Γ] [Countable Γ]
    (f : MonoidAlgebra ℤ Γ) : TopologicalSpace.MetrizableSpace (AlgebraicSubshift f) :=
  let _ : TopologicalSpace.MetrizableSpace (Γ → AddCircle (1 : ℝ)) :=
    UniformSpace.metrizableSpace
  Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- Metrizability of `AlgebraicPontryaginDual f` over a countable group $\Gamma$. -/
instance instMetrizableSpaceAlgebraicPontryaginDual {Γ : Type*} [Group Γ] [Countable Γ]
    (f : MonoidAlgebra ℤ Γ) : TopologicalSpace.MetrizableSpace (AlgebraicPontryaginDual f) :=
  (algebraicPontryaginDualHomeomorph f).isEmbedding.metrizableSpace

section SubshiftTopology

variable {Γ : Type*} [Group Γ]

private lemma norm_intGroupRingToLpOne_pos {f : MonoidAlgebra ℤ Γ}
    (hf : IsUnit (intGroupRingToLpOne f)) : 0 < ‖intGroupRingToLpOne f‖ := by
  have hle : (1 : ℝ) ≤ ‖intGroupRingToLpOne f‖ *
      ‖(↑hf.unit⁻¹ : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)‖ := by
    rw [← norm_one (α := DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ), ← IsUnit.mul_val_inv hf]
    exact DiscreteConvolution.MonoidLpOneAlgebra.norm_mul_le _ _
  by_contra hnp
  have hz : ‖intGroupRingToLpOne f‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg _)
  rw [hz, zero_mul] at hle; linarith

private lemma exists_coord_one_uniform_delta (f : MonoidAlgebra ℤ Γ)
    {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f)))
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ a b : AlgebraicSubshift f,
      @dist _ ms.toDist a b ≤ δ → dist (a.1 1) (b.1 1) < r := by
  have hcomp : @CompactSpace (AlgebraicSubshift f) ms.toUniformSpace.toTopologicalSpace :=
    htop ▸ instCompactSpaceAlgebraicSubshift f
  have hcont : @Continuous (AlgebraicSubshift f) (AddCircle (1 : ℝ))
      ms.toUniformSpace.toTopologicalSpace _ (fun a : AlgebraicSubshift f ↦ a.1 (1 : Γ)) := by
    rw [htop]; exact (continuous_apply (1 : Γ)).comp continuous_subtype_val
  have huc : @UniformContinuous (AlgebraicSubshift f) (AddCircle (1 : ℝ))
      ms.toUniformSpace _ (fun a : AlgebraicSubshift f ↦ a.1 (1 : Γ)) :=
    @CompactSpace.uniformContinuous_of_continuous _ _ ms.toUniformSpace _ hcomp _ hcont
  obtain ⟨δ, hδ, huc'⟩ :=
    (@Metric.uniformContinuous_iff _ _ ms.toPseudoMetricSpace _ _).mp huc r hr
  exact ⟨δ / 2, half_pos hδ, fun a b hab ↦ huc' (lt_of_le_of_lt hab (half_lt_self hδ))⟩

private lemma continuous_dist_of_compatible (f : MonoidAlgebra ℤ Γ)
    {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f))) :
    Continuous (fun p : AlgebraicSubshift f × AlgebraicSubshift f ↦ @dist _ ms.toDist p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun ⟨a, b⟩ ↦ by
    have ha : Tendsto Prod.fst (𝓝 (a, b))
        (@nhds _ ms.toUniformSpace.toTopologicalSpace a) := by
      rw [htop]; exact continuous_fst.continuousAt
    have hb : Tendsto Prod.snd (𝓝 (a, b))
        (@nhds _ ms.toUniformSpace.toTopologicalSpace b) := by
      rw [htop]; exact continuous_snd.continuousAt
    exact @Filter.Tendsto.dist (AlgebraicSubshift f) _ ms.toPseudoMetricSpace Prod.fst Prod.snd
      (𝓝 (a, b)) a b ha hb

private lemma exists_finset_cylinder_dist_lt (f : MonoidAlgebra ℤ Γ)
    {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f))) {ε : ℝ} (hε : 0 < ε) :
    ∃ W₁ : Finset Γ, 1 ∈ W₁ ∧ ∃ r > 0, ∀ a b : AlgebraicSubshift f,
      (∀ t ∈ W₁, dist (a.1 t) (b.1 t) ≤ r) → @dist _ ms.toDist a b < ε := by
  classical
  have hunif : ms.toUniformSpace = (inferInstance : UniformSpace (AlgebraicSubshift f)) :=
    unique_uniformity_of_compact htop rfl
  have hmem : {p : AlgebraicSubshift f × AlgebraicSubshift f | @dist _ ms.toDist p.1 p.2 < ε} ∈
      @uniformity (AlgebraicSubshift f) inferInstance := by
    rw [← hunif]; exact @Metric.dist_mem_uniformity _ ms.toPseudoMetricSpace ε hε
  rw [uniformity_subtype, Filter.mem_comap] at hmem
  obtain ⟨V, hV, hVsub⟩ := hmem
  rw [Pi.uniformity, Filter.mem_iInf'] at hV
  obtain ⟨I, hIfin, W, hW, -, rfl, -⟩ := hV
  choose U_t hUt hUtsub using fun t ↦ Filter.mem_comap.mp (hW t)
  choose δ hδ_pos hδ_sub using fun t ↦ Metric.uniformity_basis_dist_le.mem_iff.mp (hUt t)
  let W₁ : Finset Γ := insert 1 hIfin.toFinset
  have hW₁_ne : W₁.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  refine ⟨W₁, Finset.mem_insert_self 1 _, W₁.inf' hW₁_ne δ,
    (Finset.lt_inf'_iff hW₁_ne).mpr (fun t _ ↦ hδ_pos t), fun a b hab ↦ ?_⟩
  have hpair : (a, b) ∈
      {p : AlgebraicSubshift f × AlgebraicSubshift f | @dist _ ms.toDist p.1 p.2 < ε} :=
    hVsub <| Set.mem_iInter₂.mpr fun t ht ↦ hUtsub t (hδ_sub t <|
      (hab t (Finset.mem_insert_of_mem (hIfin.mem_toFinset.mpr ht))).trans
        (Finset.inf'_le δ (Finset.mem_insert_of_mem (hIfin.mem_toFinset.mpr ht))))
  exact hpair

private lemma canonicalIntLift_eq_zero_of_norm_le {f : MonoidAlgebra ℤ Γ} {ε₁ : ℝ}
    (hε₁ : ε₁ ≤ 1 / (2 * ‖intGroupRingToLpOne f‖)) {y₀ : AlgebraicSubshift f} {q : Γ}
    (hcoord : ∀ t ∈ f.coeff.support, ‖y₀.1 (q * t)‖ ≤ ε₁) :
    (canonicalIntLift y₀).1 q = 0 := by
  have hval_lt : |(↑((canonicalIntLift y₀).1 q) : ℝ)| < 1 := by
    rw [← BoundedIntSeq.toLpInfty_apply, toLpInfty_canonicalIntLift,
      rightConvLpInfty_intGroupRingToLpOne_apply]
    calc |∑ t ∈ f.coeff.support, (f.coeff t : ℝ) * torusLiftLpInfty y₀.1 (q * t)|
        ≤ ∑ t ∈ f.coeff.support, |(f.coeff t : ℝ)| * ε₁ :=
          ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
            ).trans <| Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
              (by rw [torusLiftLpInfty_apply, abs_torusRep_eq_norm]; exact hcoord t ht)
              (abs_nonneg _)
      _ = ‖intGroupRingToLpOne f‖ * ε₁ := by rw [← Finset.sum_mul, norm_intGroupRingToLpOne]
      _ ≤ ‖intGroupRingToLpOne f‖ * (1 / (2 * ‖intGroupRingToLpOne f‖)) :=
          mul_le_mul_of_nonneg_left hε₁ (norm_nonneg _)
      _ < 1 := by
          rcases eq_or_lt_of_le (norm_nonneg (intGroupRingToLpOne f)) with hz | hpos
          · rw [← hz, zero_mul]; exact zero_lt_one
          · have hne : ‖intGroupRingToLpOne f‖ ≠ 0 := hpos.ne'
            linarith [show ‖intGroupRingToLpOne f‖ * (1 / (2 * ‖intGroupRingToLpOne f‖)) =
              1 / 2 by field_simp]
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast hval_lt)

/-- Expansiveness of the left $\Gamma$-action on `AlgebraicSubshift f` for any compatible metric
when `intGroupRingToLpOne f` is invertible in $\ell^1(\Gamma, \mathbb{R})$. -/
theorem isExpansiveAction_algebraicSubshift_of_compatible_metric (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f)) {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f))) :
    @IsExpansiveAction Γ (AlgebraicSubshift f) ms.toPseudoMetricSpace _ := by
  have hnorm_pos : 0 < ‖intGroupRingToLpOne f‖ := norm_intGroupRingToLpOne_pos hf
  let c : ℝ := min (1 / 3) (1 / (2 * ‖intGroupRingToLpOne f‖))
  obtain ⟨d, hd_pos, hd⟩ := exists_coord_one_uniform_delta f htop
    (r := c) (lt_min (by positivity) (by positivity))
  refine ⟨d, hd_pos, fun x y hxy ↦ sub_eq_zero.mp ?_⟩
  set z : AlgebraicSubshift f := x - y
  have hv_zero : canonicalIntLift z = 0 := Subtype.ext <| funext fun s ↦
    canonicalIntLift_eq_zero_of_norm_le (ε₁ := c) (min_le_right _ _) fun t _ ↦ by
      have hlt := hd ((s * t)⁻¹ • x) ((s * t)⁻¹ • y) (hxy (s * t)⁻¹)
      rw [coe_smul_algebraicSubshift_apply, coe_smul_algebraicSubshift_apply, inv_inv, mul_one,
        dist_eq_norm] at hlt
      exact (hlt : ‖(x - y).1 (s * t)‖ < c).le
  have hcode := homomorphicCoding_canonicalIntLift hf z
  rw [hv_zero, map_zero] at hcode; exact hcode.symm

/-- Expansiveness of the left $\Gamma$-action on `AlgebraicPontryaginDual f` for any compatible
metric when `intGroupRingToLpOne f` is invertible in $\ell^1(\Gamma, \mathbb{R})$. -/
theorem isExpansiveAction_algebraicPontryaginDual_of_compatible_metric (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f)) {ms : MetricSpace (AlgebraicPontryaginDual f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicPontryaginDual f))) :
    @IsExpansiveAction Γ (AlgebraicPontryaginDual f) ms.toPseudoMetricSpace _ := by
  let msSub : MetricSpace (AlgebraicSubshift f) :=
    @Topology.IsEmbedding.comapMetricSpace (AlgebraicSubshift f) (AlgebraicPontryaginDual f)
      (inferInstance : TopologicalSpace (AlgebraicSubshift f)) ms
      (algebraicPontryaginDualHomeomorph f).symm
      (by rw [htop]; exact (algebraicPontryaginDualHomeomorph f).symm.isEmbedding)
  have htopSub : msSub.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f)) := rfl
  obtain ⟨d, hd, hexp⟩ := isExpansiveAction_algebraicSubshift_of_compatible_metric f hf htopSub
  have hcont : @Continuous (AlgebraicPontryaginDual f) (AlgebraicSubshift f)
      ms.toUniformSpace.toTopologicalSpace msSub.toUniformSpace.toTopologicalSpace
      (algebraicPontryaginDualHomeomorph f) := by
    rw [htop, htopSub]; exact (algebraicPontryaginDualHomeomorph f).continuous
  have huc : @UniformContinuous (AlgebraicPontryaginDual f) (AlgebraicSubshift f)
      ms.toUniformSpace msSub.toUniformSpace (algebraicPontryaginDualHomeomorph f) :=
    @CompactSpace.uniformContinuous_of_continuous _ _ ms.toUniformSpace msSub.toUniformSpace
      (htop ▸ instCompactSpaceAlgebraicPontryaginDual f) _ hcont
  obtain ⟨δ, hδ, huc'⟩ :=
    (@Metric.uniformContinuous_iff _ _ ms.toPseudoMetricSpace msSub.toPseudoMetricSpace _).mp
      huc d hd
  refine ⟨δ / 2, half_pos hδ, fun y₁ y₂ hy ↦ (algebraicPontryaginDualHomeomorph f).injective
    (hexp _ _ fun s ↦ ?_)⟩
  have hle : @dist _ msSub.toDist (s • algebraicPontryaginDualHomeomorph f y₁)
      (s • algebraicPontryaginDualHomeomorph f y₂) ≤ d := by
    rw [← algebraicPontryaginDualHomeomorph_smul, ← algebraicPontryaginDualHomeomorph_smul]
    exact (huc' (lt_of_le_of_lt (hy s) (half_lt_self hδ))).le
  exact hle

/-- Expansiveness of `AlgebraicSubshift f` equipped with its canonical metrizable metric over a
countable group $\Gamma$. -/
theorem isExpansiveAction_algebraicSubshift [Countable Γ] (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f)) :
    let ms : MetricSpace (AlgebraicSubshift f) :=
      TopologicalSpace.metrizableSpaceMetric (AlgebraicSubshift f)
    @IsExpansiveAction Γ (AlgebraicSubshift f) ms.toPseudoMetricSpace _ :=
  isExpansiveAction_algebraicSubshift_of_compatible_metric f hf rfl

/-- Expansiveness of `AlgebraicPontryaginDual f` equipped with its canonical metrizable metric over
a countable group $\Gamma$. -/
theorem isExpansiveAction_algebraicPontryaginDual [Countable Γ] (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f)) :
    let ms : MetricSpace (AlgebraicPontryaginDual f) :=
      TopologicalSpace.metrizableSpaceMetric (AlgebraicPontryaginDual f)
    @IsExpansiveAction Γ (AlgebraicPontryaginDual f) ms.toPseudoMetricSpace _ :=
  isExpansiveAction_algebraicPontryaginDual_of_compatible_metric f hf rfl

/-- The homoclinic subgroup $\Delta(X_f) = \{x \in X_f \mid x_s \to 0 \text{ as } s \to \infty\}$
of `AlgebraicSubshift f`. -/
def homoclinicSubgroup (f : MonoidAlgebra ℤ Γ) : AddSubgroup (AlgebraicSubshift f) where
  carrier := {x : AlgebraicSubshift f | Tendsto (fun s : Γ ↦ x.1 s) Filter.cofinite (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} hx hy := show Tendsto (fun s : Γ ↦ (x + y).1 s) Filter.cofinite (𝓝 0) by
    simpa only [AddSubgroup.coe_add, Pi.add_apply, add_zero] using hx.add hy
  neg_mem' {x} hx := show Tendsto (fun s : Γ ↦ (-x).1 s) Filter.cofinite (𝓝 0) by
    simpa only [AddSubgroup.coe_neg, Pi.neg_apply, neg_zero] using hx.neg

lemma homoclinicSubgroup_def (f : MonoidAlgebra ℤ Γ) :
    (homoclinicSubgroup f : Set (AlgebraicSubshift f)) =
      {x : AlgebraicSubshift f | Tendsto (fun s : Γ ↦ x.1 s) Filter.cofinite (𝓝 0)} := rfl

@[simp, grind =] lemma mem_homoclinicSubgroup_iff {f : MonoidAlgebra ℤ Γ}
    {x : AlgebraicSubshift f} :
    x ∈ homoclinicSubgroup f ↔ Tendsto (fun s : Γ ↦ x.1 s) Filter.cofinite (𝓝 0) := Iff.rfl

/-- Metric characterization of `homoclinicSubgroup f`: under any compatible metric `ms`,
`x ∈ homoclinicSubgroup f` if and only if `dist (s • x) 0 → 0` along `Filter.cofinite`. -/
theorem mem_homoclinicSubgroup_iff_tendsto_dist {f : MonoidAlgebra ℤ Γ}
    {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f)))
    {x : AlgebraicSubshift f} :
    x ∈ homoclinicSubgroup f ↔
      Tendsto (fun s : Γ ↦ @dist _ ms.toDist (s • x) 0) Filter.cofinite (𝓝 0) := by
  rw [mem_homoclinicSubgroup_iff]
  refine ⟨fun hx ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun hdist ↦ ?_⟩
  · obtain ⟨W₁, _, r, hr, hW₁⟩ := exists_finset_cylinder_dist_lt f htop hε
    have hev : ∀ t ∈ W₁, ∀ᶠ s in Filter.cofinite, dist ((s • x).1 t) 0 ≤ r := fun t _ ↦ by
      have hinj : Injective (fun s : Γ ↦ s⁻¹ * t) :=
        (mul_left_injective t).comp (Equiv.inv Γ).injective
      filter_upwards [(Metric.tendsto_nhds.mp (hx.comp hinj.tendsto_cofinite)) r hr] with s hs
      exact hs.le
    filter_upwards [(Filter.eventually_all_finset W₁).mpr hev] with s hs
    have hnn : 0 ≤ @dist _ ms.toDist (s • x) 0 := @dist_nonneg _ ms.toPseudoMetricSpace _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hW₁ (s • x) 0 fun t ht ↦ hs t ht
  · have hlim0 : Tendsto (fun s : Γ ↦ s • x) Filter.cofinite
        (@nhds _ ms.toUniformSpace.toTopologicalSpace (0 : AlgebraicSubshift f)) :=
      (@tendsto_iff_dist_tendsto_zero _ _ ms.toPseudoMetricSpace _ _ _).mpr hdist
    rw [htop] at hlim0
    have hcont1 : Continuous (fun a : AlgebraicSubshift f ↦ a.1 (1 : Γ)) :=
      (continuous_apply (1 : Γ)).comp continuous_subtype_val
    have h1 : Tendsto (fun s : Γ ↦ x.1 s⁻¹) Filter.cofinite (𝓝 0) := by
      have h0 : (0 : AlgebraicSubshift f).1 (1 : Γ) = (0 : AddCircle (1 : ℝ)) := rfl
      simpa only [Function.comp_def, coe_smul_algebraicSubshift_apply, mul_one, h0] using
        hcont1.continuousAt.tendsto.comp hlim0
    have h2 : Tendsto (fun s : Γ ↦ x.1 s⁻¹⁻¹) Filter.cofinite (𝓝 0) :=
      h1.comp (Equiv.inv Γ).injective.tendsto_cofinite
    simpa only [inv_inv] using h2

end SubshiftTopology
end ExpansivenessAndHomoclinic

/-! ### 4. Finite shadowing, homoclinic approximation, and specification (Theorem 1.2) -/

noncomputable section SpecificationTheorem
section GeneralGroup
variable {Γ : Type*} [Group Γ]

private lemma dist_homomorphicCoding_apply_le {f : MonoidAlgebra ℤ Γ}
    (hf : IsUnit (intGroupRingToLpOne f)) {W₂ : Finset Γ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hW₂_tail : ‖(↑hf.unit⁻¹ : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)‖ -
      (∑ t ∈ W₂, ‖(↑hf.unit⁻¹ : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ).ofConv t‖) ≤
        ε₁ / (2 * ‖intGroupRingToLpOne f‖))
    {u v : BoundedIntSeq Γ} (hu : ‖u.toLpInfty‖ ≤ ‖intGroupRingToLpOne f‖ / 2)
    (hv : ‖v.toLpInfty‖ ≤ ‖intGroupRingToLpOne f‖ / 2) (q : Γ)
    (hagree : ∀ w ∈ W₂, u.1 (q * w) = v.1 (q * w)) :
    dist ((homomorphicCoding hf u).1 q) ((homomorphicCoding hf v).1 q) ≤ ε₁ / 2 := by
  have hnorm_pos : 0 < ‖intGroupRingToLpOne f‖ := norm_intGroupRingToLpOne_pos hf
  rw [coe_homomorphicCoding, coe_homomorphicCoding]
  refine (dist_projTorus_apply_le _ _ q).trans ?_
  let g : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ := ↑hf.unit⁻¹
  have hdiff := abs_rightConvLpInfty_sub_le_of_eq_on_mul g hW₂_tail u.toLpInfty v.toLpInfty q
    (fun w hw ↦ by simp [hagree w hw])
  have hmul : ε₁ / (2 * ‖intGroupRingToLpOne f‖) * ‖intGroupRingToLpOne f‖ = ε₁ / 2 := by
    have hne : ‖intGroupRingToLpOne f‖ ≠ 0 := hnorm_pos.ne'
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hne]
  exact hdiff.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq hmul)

/-- **Non-periodic finite-patch shadowing** on `AlgebraicSubshift f`: for any `ε > 0`, there exists
a finite set `F_tilde` containing `1` such that any family `x : Fin m → AlgebraicSubshift f` on
finite patches `F_sub` with `F_tilde * F_sub i` disjoint from `F_sub j` (`i ≠ j`) can be shadowed
within `ε` by a point `y : AlgebraicSubshift f`. -/
theorem exists_shadowing_patch_algebraicSubshift (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f))
    {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F_tilde : Finset Γ, 1 ∈ F_tilde ∧ ∀ (m : ℕ) (F_sub : Fin m → Finset Γ),
      Pairwise (fun i j ↦ Disjoint ((F_tilde : Set Γ) * (F_sub i : Set Γ)) (F_sub j : Set Γ)) →
      ∀ x : Fin m → AlgebraicSubshift f, ∃ y : AlgebraicSubshift f,
        ∀ i : Fin m, ∀ s ∈ F_sub i, @dist _ ms.toDist (s • x i) (s • y) < ε := by
  classical
  have hnorm_pos : 0 < ‖intGroupRingToLpOne f‖ := norm_intGroupRingToLpOne_pos hf
  obtain ⟨W₁, h1W₁, r₁, hr₁, hW₁⟩ := exists_finset_cylinder_dist_lt f htop hε
  let ε₁ : ℝ := min (r₁ / 2) (1 / (2 * ‖intGroupRingToLpOne f‖))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hr₁) (by positivity)
  obtain ⟨W₂, h1W₂, hW₂_tail⟩ := exists_finset_tail_lt
    (↑hf.unit⁻¹ : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ)
    (div_pos hε₁_pos (mul_pos two_pos hnorm_pos))
  let U₁ : Finset Γ := W₁ * W₂
  have h1U₁ : (1 : Γ) ∈ U₁ := by simpa only [mul_one] using Finset.mul_mem_mul h1W₁ h1W₂
  let F_tilde : Finset Γ := U₁ * U₁⁻¹
  have h1F : (1 : Γ) ∈ F_tilde := by
    simpa only [mul_inv_cancel] using Finset.mul_mem_mul h1U₁ (Finset.inv_mem_inv h1U₁)
  refine ⟨F_tilde, h1F, fun m F_sub hdisj x ↦ ?_⟩
  have hpatch_disj : Pairwise (fun i j : Fin m ↦
      Disjoint ((F_sub i : Set Γ)⁻¹ * (U₁ : Set Γ)) ((F_sub j : Set Γ)⁻¹ * (U₁ : Set Γ))) := by
    intro i j hij; rw [Set.disjoint_left]; intro q hqi hqj
    obtain ⟨a_inv, ha, u₁, hu₁, rfl⟩ := Set.mem_mul.mp hqi
    have haF : a_inv⁻¹ ∈ F_sub i := Set.mem_inv.mp ha
    obtain ⟨b_inv, hb, u₂, hu₂, heq⟩ := Set.mem_mul.mp hqj
    have hbF : b_inv⁻¹ ∈ F_sub j := Set.mem_inv.mp hb
    have hb_eq : b_inv⁻¹ = (u₂ * u₁⁻¹) * a_inv⁻¹ := by
      have hinv : u₁⁻¹ * a_inv⁻¹ = u₂⁻¹ * b_inv⁻¹ := by
        simpa [mul_inv_rev] using congrArg Inv.inv heq.symm
      calc b_inv⁻¹ = u₂ * (u₂⁻¹ * b_inv⁻¹) := by simp
        _ = (u₂ * u₁⁻¹) * a_inv⁻¹ := by rw [← hinv, mul_assoc]
    have hmemF : u₂ * u₁⁻¹ ∈ (F_tilde : Set Γ) := by
      rw [Finset.coe_mul, Finset.coe_inv]
      exact Set.mul_mem_mul hu₂ (Set.inv_mem_inv.mpr hu₁)
    exact Set.disjoint_left.mp (hdisj hij)
      (hb_eq ▸ Set.mul_mem_mul hmemF (Finset.mem_coe.mpr haF)) (Finset.mem_coe.mpr hbF)
  let v_fun : Γ → ℤ := fun s ↦
    ∑ i : Fin m, if s ∈ (F_sub i : Set Γ)⁻¹ * (U₁ : Set Γ) then
      (canonicalIntLift (x i)).1 s else 0
  have hv_eq : ∀ (i : Fin m) {s : Γ}, s ∈ (F_sub i : Set Γ)⁻¹ * (U₁ : Set Γ) →
      v_fun s = (canonicalIntLift (x i)).1 s := fun i {s} hs ↦
    (Finset.sum_eq_single i
      (fun j _ hji ↦ ite_eq_right (Set.disjoint_left.mp (hpatch_disj hji.symm) hs))
      fun hi ↦ absurd (Finset.mem_univ i) hi).trans (ite_eq_left hs)
  have hv_bound : ∀ s : Γ, |(v_fun s : ℝ)| ≤ ‖intGroupRingToLpOne f‖ / 2 := fun s ↦ by
    by_cases hex : ∃ i : Fin m, s ∈ (F_sub i : Set Γ)⁻¹ * (U₁ : Set Γ)
    · obtain ⟨i, hs⟩ := hex
      rw [hv_eq i hs]
      exact (BoundedIntSeq.abs_coe_le_supNorm _ s).trans (supNorm_canonicalIntLift_le _)
    · rw [show v_fun s = 0 from Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hs ↦ hex ⟨i, hs⟩]
      simp [div_nonneg (norm_nonneg _) zero_le_two]
  let v : BoundedIntSeq Γ := ⟨v_fun, ⟨‖intGroupRingToLpOne f‖ / 2, by
    rintro _ ⟨s, rfl⟩; exact hv_bound s⟩⟩
  have hv_norm : ‖v.toLpInfty‖ ≤ ‖intGroupRingToLpOne f‖ / 2 :=
    lp.norm_le_of_forall_le (by positivity) fun s ↦ by
      simpa only [BoundedIntSeq.toLpInfty_apply, Real.norm_eq_abs] using hv_bound s
  refine ⟨homomorphicCoding hf v, fun i s hs ↦ hW₁ (s • x i) (s • homomorphicCoding hf v)
    fun t ht ↦ ?_⟩
  rw [coe_smul_algebraicSubshift_apply, coe_smul_algebraicSubshift_apply,
    ← homomorphicCoding_canonicalIntLift hf (x i)]
  have hhalf := dist_homomorphicCoding_apply_le hf hε₁_pos hW₂_tail
    (by rw [BoundedIntSeq.norm_toLpInfty]; exact supNorm_canonicalIntLift_le (x i)) hv_norm
    (s⁻¹ * t) fun w hw ↦ (hv_eq i (by
      rw [mul_assoc]; exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hs)
        (by rw [Finset.coe_mul]; exact Set.mul_mem_mul ht hw))).symm
  linarith [min_le_left (r₁ / 2) (1 / (2 * ‖intGroupRingToLpOne f‖))]

private lemma canonicalIntLift_eq_zero_outside_mul [DecidableEq Γ] {f : MonoidAlgebra ℤ Γ}
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ 1 / (2 * ‖intGroupRingToLpOne f‖))
    {U₁ W₃ F_i : Finset Γ} {y₀ : AlgebraicSubshift f}
    (hout : ∀ p : Γ, p ∉ (W₃ : Set Γ) * ((U₁⁻¹ * F_i : Finset Γ) : Set Γ) → ‖y₀.1 p⁻¹‖ ≤ ε₁)
    {q : Γ}
    (hq : q ∉ (F_i : Set Γ)⁻¹ *
      ((U₁ * W₃⁻¹ * insert 1 (f.coeff.support)⁻¹ : Finset Γ) : Set Γ)) :
    (canonicalIntLift y₀).1 q = 0 :=
  canonicalIntLift_eq_zero_of_norm_le hε₁ fun t ht ↦ by
    have hbound := hout (q * t)⁻¹ fun hmem ↦ hq <| by
      obtain ⟨w₃, hw₃, e, he, hwe⟩ := Set.mem_mul.mp hmem
      obtain ⟨u₁_inv, hu₁, a, ha, rfl⟩ := Finset.mem_mul.mp he
      have hu₁_mem : u₁_inv⁻¹ ∈ U₁ := Finset.mem_inv'.mp hu₁
      have hinv := congrArg Inv.inv hwe
      simp only [inv_inv, mul_inv_rev] at hinv
      have hq_eq : q = a⁻¹ * (u₁_inv⁻¹ * w₃⁻¹ * t⁻¹) := by
        calc q = (q * t) * t⁻¹ := by simp
          _ = (a⁻¹ * u₁_inv⁻¹ * w₃⁻¹) * t⁻¹ := by rw [← hinv]
          _ = a⁻¹ * (u₁_inv⁻¹ * w₃⁻¹ * t⁻¹) := by simp [mul_assoc]
      rw [hq_eq]
      exact Set.mul_mem_mul (Set.inv_mem_inv.mpr ha)
        (Finset.mul_mem_mul (Finset.mul_mem_mul hu₁_mem (Finset.inv_mem_inv hw₃))
          (Finset.mem_insert_of_mem (Finset.inv_mem_inv ht)))
    simpa only [inv_inv] using hbound

end GeneralGroup

/-- **Homoclinic approximation** on `AlgebraicSubshift f`: for a countable group $\Gamma$, expansive
constant `d`, and `ε ∈ (0, d)`, there exists a finite set `W₃` containing `1` such that for any
finite patch `F₁` and `x : AlgebraicSubshift f`, there exists `y ∈ homoclinicSubgroup f` shadowing
`x` within `ε` on `F₁` and bounded by `ε` from `0` outside `W₃ * F₁`. -/
theorem exists_homoclinic_approx_algebraicSubshift
    {Γ : Type*} [Group Γ] [Countable Γ] (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f)) {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f))) {d : ℝ}
    (hexp : ∀ a b : AlgebraicSubshift f,
      (∀ s : Γ, @dist _ ms.toDist (s • a) (s • b) ≤ d) → a = b)
    {ε : ℝ} (hε : 0 < ε) (hεd : ε < d) :
    ∃ W₃ : Finset Γ, 1 ∈ W₃ ∧ ∀ (F₁ : Finset Γ) (x : AlgebraicSubshift f),
      ∃ y ∈ homoclinicSubgroup f,
        (∀ s ∈ F₁, @dist _ ms.toDist (s • x) (s • y) ≤ ε) ∧
        ∀ s : Γ, s ∉ (W₃ : Set Γ) * (F₁ : Set Γ) → @dist _ ms.toDist (s • y) 0 ≤ ε := by
  classical
  have hdist_cont := continuous_dist_of_compatible f htop
  obtain ⟨F₀, h1F₀, hF₀⟩ := exists_shadowing_patch_algebraicSubshift f hf htop hε
  let W₃ : Finset Γ := F₀ ∪ F₀⁻¹
  refine ⟨W₃, Finset.mem_union_left _ h1F₀, fun F₁ x ↦ ?_⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Γ
  let E : ℕ → Finset Γ := fun n ↦ ((Finset.range n).image enum) \ (W₃ * F₁)
  have hstep : ∀ n : ℕ, ∃ yn : AlgebraicSubshift f,
      (∀ s ∈ F₁, @dist _ ms.toDist (s • x) (s • yn) ≤ ε) ∧
      ∀ s ∈ E n, @dist _ ms.toDist (s • yn) 0 ≤ ε := fun n ↦ by
    let F_pair : Fin 2 → Finset Γ := ![F₁, E n]
    have hdisj : Pairwise (fun i j : Fin 2 ↦
        Disjoint ((F₀ : Set Γ) * (F_pair i : Set Γ)) (F_pair j : Set Γ)) := by
      intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [Set.disjoint_left]; intro g hg1 hg2
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg1
        exact (Finset.mem_sdiff.mp hg2).2 (Finset.mul_mem_mul (Finset.mem_union_left _ ha) hb)
      · rw [Set.disjoint_left]; intro g hg1 hg2
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg1
        have ha' : a⁻¹ ∈ W₃ := Finset.mem_union_right _ (Finset.inv_mem_inv ha)
        have hb' : a * b ∈ F₁ := hg2
        exact (Finset.mem_sdiff.mp hb).2
          (by simpa only [inv_mul_cancel_left] using Finset.mul_mem_mul ha' hb')
      · exact absurd rfl hij
    obtain ⟨yn, hyn⟩ := hF₀ 2 F_pair hdisj ![x, 0]
    refine ⟨yn, fun s hs ↦ (hyn 0 s hs).le, fun s hs ↦ ?_⟩
    have h1 := (hyn 1 s hs).le
    have hcomm := @dist_comm _ ms.toPseudoMetricSpace (0 : AlgebraicSubshift f) (s • yn)
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, smul_zero, hcomm] using h1
  choose y_seq hy_F₁ hy_E using hstep
  obtain ⟨y, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq y_seq
  have hy_shad : ∀ s ∈ F₁, @dist _ ms.toDist (s • x) (s • y) ≤ ε := fun s hs ↦
    le_of_tendsto ((hdist_cont.comp (continuous_const.prodMk (continuous_const_smul s))
      ).continuousAt.tendsto.comp hφ_lim) (Eventually.of_forall fun k ↦ hy_F₁ (φ k) s hs)
  have hy_out : ∀ s : Γ, s ∉ (W₃ : Set Γ) * (F₁ : Set Γ) →
      @dist _ ms.toDist (s • y) 0 ≤ ε := fun s hs ↦ by
    obtain ⟨N, rfl⟩ := henum s
    refine le_of_tendsto ((hdist_cont.comp ((continuous_const_smul (enum N)).prodMk
      continuous_const)).continuousAt.tendsto.comp hφ_lim)
      (Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ hy_E (φ k) (enum N)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
          ⟨N, Finset.mem_range.mpr (lt_of_lt_of_le hk (hφ_mono.id_le k)), rfl⟩,
          fun hmem ↦ hs (by rwa [← Finset.coe_mul, Finset.mem_coe])⟩)⟩)
  have hy_hom : y ∈ homoclinicSubgroup f := by
    rw [mem_homoclinicSubgroup_iff_tendsto_dist htop]
    have hcomp : @CompactSpace (AlgebraicSubshift f) ms.toUniformSpace.toTopologicalSpace :=
      htop ▸ instCompactSpaceAlgebraicSubshift f
    have hcs : @ContinuousConstSMul Γ (AlgebraicSubshift f)
        ms.toUniformSpace.toTopologicalSpace _ := htop ▸ inferInstance
    have hcof : ∀ᶠ s : Γ in Filter.cofinite,
        @dist _ ms.toDist (s • y) (s • (0 : AlgebraicSubshift f)) ≤ d := by
      rw [Filter.eventually_cofinite]
      refine ((W₃ * F₁).finite_toSet).subset fun s hs ↦ ?_
      by_contra hnot; exact hs (by
        rw [smul_zero]; exact (hy_out s (by rwa [← Finset.coe_mul, Finset.mem_coe])).trans hεd.le)
    have hlim := @tendsto_dist_smul_cofinite_of_forall_le Γ (AlgebraicSubshift f) _ ms hcomp _ hcs d
      hexp y 0 hcof
    simpa only [show ∀ s : Γ, s • (0 : AlgebraicSubshift f) = 0 from smul_zero] using hlim
  exact ⟨y, hy_hom, hy_shad, hy_out⟩

/-- **Specification for algebraic group actions** on `AlgebraicSubshift f` with any compatible
metric: for a countable discrete group $\Gamma$ and $f \in \mathbb{Z}\Gamma$ invertible in
$\ell^1(\Gamma, \mathbb{R})$, the left $\Gamma$-action on `AlgebraicSubshift f` has the group
specification property. -/
theorem hasGroupSpecification_algebraicSubshift_of_compatible_metric
    {Γ : Type*} [Group Γ] [Countable Γ] (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f))
    {ms : MetricSpace (AlgebraicSubshift f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f))) :
    @HasGroupSpecification Γ (AlgebraicSubshift f) _ ms.toPseudoMetricSpace _ := by
  classical
  intro ε hε
  have hnorm_pos : 0 < ‖intGroupRingToLpOne f‖ := norm_intGroupRingToLpOne_pos hf
  obtain ⟨W₁, h1W₁, r₁, hr₁, hW₁⟩ := exists_finset_cylinder_dist_lt f htop hε
  let ε₁ : ℝ := min (r₁ / 2) (1 / (2 * ‖intGroupRingToLpOne f‖))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hr₁) (by positivity)
  let g : DiscreteConvolution.MonoidLpOneAlgebra ℝ Γ := ↑hf.unit⁻¹
  obtain ⟨W₂, h1W₂, hW₂_tail⟩ := exists_finset_tail_lt g
    (div_pos hε₁_pos (mul_pos two_pos hnorm_pos))
  obtain ⟨d, hd_pos, hexp⟩ :=
    isExpansiveAction_algebraicSubshift_of_compatible_metric f hf htop
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_coord_one_uniform_delta f htop hε₁_pos
  obtain ⟨W₃, h1W₃, hW₃⟩ := exists_homoclinic_approx_algebraicSubshift f hf htop hexp
    (ε := min (d / 2) δ₀)
    (lt_min (half_pos hd_pos) hδ₀_pos) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd_pos))
  let W : Finset Γ := insert 1 (f.coeff.support)⁻¹
  let U₁ : Finset Γ := W₁ * W₂
  have h1U₁ : (1 : Γ) ∈ U₁ := by simpa only [mul_one] using Finset.mul_mem_mul h1W₁ h1W₂
  let U : Finset Γ := U₁ * W₃⁻¹ * W
  have h1U : (1 : Γ) ∈ U := by
    have h1W₃' : (1 : Γ) ∈ W₃⁻¹ := by simpa only [inv_one] using Finset.inv_mem_inv h1W₃
    have h1U₂ : (1 : Γ) ∈ U₁ * W₃⁻¹ := by simpa only [mul_one] using Finset.mul_mem_mul h1U₁ h1W₃'
    simpa only [mul_one] using Finset.mul_mem_mul h1U₂ (Finset.mem_insert_self 1 _)
  let F : Finset Γ := U * U⁻¹
  have h1F : (1 : Γ) ∈ F := by
    simpa only [mul_inv_cancel] using Finset.mul_mem_mul h1U (Finset.inv_mem_inv h1U)
  refine ⟨F, ⟨1, h1F⟩, fun m _ F_sub H hdisj1 hdisj2 x ↦ ?_⟩
  let E : Fin m → Finset Γ := fun i ↦ U₁⁻¹ * F_sub i
  choose y_hom _ hy_hom_shad hy_hom_out using fun i : Fin m ↦ hW₃ (E i) (x i)
  let u : Fin m → BoundedIntSeq Γ := fun i ↦ canonicalIntLift (y_hom i)
  have hu_supp : ∀ (i : Fin m) {q : Γ},
      q ∉ (F_sub i : Set Γ)⁻¹ * (U : Set Γ) → (u i).1 q = 0 := fun i {q} hq ↦
    canonicalIntLift_eq_zero_outside_mul (ε₁ := ε₁) (min_le_right _ _)
      (fun p hp ↦ by
        have hlt := hδ₀ (p • y_hom i) 0 ((hy_hom_out i p hp).trans (min_le_right _ _))
        have h0 : (0 : AlgebraicSubshift f).1 (1 : Γ) = (0 : AddCircle (1 : ℝ)) := rfl
        rw [coe_smul_algebraicSubshift_apply, mul_one, h0, dist_zero_right] at hlt; exact hlt.le) hq
  let Supp : H × Fin m → Set Γ := fun p ↦ (p.1 : Γ) • ((F_sub p.2 : Set Γ)⁻¹ * (U : Set Γ))
  have hSupp_unique : ∀ {q : Γ} {p₁ p₂ : H × Fin m}, q ∈ Supp p₁ → q ∈ Supp p₂ → p₁ = p₂ := by
    rintro q ⟨γ₁, i⟩ ⟨γ₂, j⟩ ⟨_, ⟨a_inv, ha, u₁, hu₁, rfl⟩, rfl⟩
      ⟨_, ⟨b_inv, hb, u₂, hu₂, rfl⟩, heq⟩
    have haF : a_inv⁻¹ ∈ (F_sub i : Set Γ) := Set.mem_inv.mp ha
    have hbF : b_inv⁻¹ ∈ (F_sub j : Set Γ) := Set.mem_inv.mp hb
    have hrel : (u₂ * u₁⁻¹) * a_inv⁻¹ = b_inv⁻¹ * ((γ₂ : Γ)⁻¹ * (γ₁ : Γ)) := by
      have heq' : (γ₂ : Γ) * (b_inv * u₂) = (γ₁ : Γ) * (a_inv * u₁) := heq
      have hinv := congrArg Inv.inv heq'
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev] at hinv
      calc (u₂ * u₁⁻¹) * a_inv⁻¹ = u₂ * ((u₁⁻¹ * a_inv⁻¹ * (γ₁ : Γ)⁻¹) * (γ₁ : Γ)) := by group
        _ = u₂ * ((u₂⁻¹ * b_inv⁻¹ * (γ₂ : Γ)⁻¹) * (γ₁ : Γ)) := by rw [hinv]
        _ = b_inv⁻¹ * ((γ₂ : Γ)⁻¹ * (γ₁ : Γ)) := by group
    have hmemL : (u₂ * u₁⁻¹) * a_inv⁻¹ ∈ (F : Set Γ) * (F_sub i : Set Γ) :=
      Set.mul_mem_mul (by
        rw [Finset.coe_mul, Finset.coe_inv]
        exact Set.mul_mem_mul hu₂ (Set.inv_mem_inv.mpr hu₁)) haF
    have hγ_eq : γ₁ = γ₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj2 i j) hmemL (hrel ▸ Set.mul_mem_mul hbF
        ⟨H.mul_mem (H.inv_mem γ₂.2) γ₁.2, fun h1 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h1).symm)⟩)
    subst hγ_eq; rw [inv_mul_cancel, mul_one] at hrel
    have hij : i = j := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj1 hne) hmemL (hrel ▸ hbF)
    subst hij; rfl
  have hterm_zero : ∀ {p : H × Fin m} {q : Γ}, q ∉ Supp p → ((p.1 : Γ) • u p.2).1 q = 0 :=
    fun {p q} hq ↦ hu_supp p.2 fun hmem ↦ hq ⟨(p.1 : Γ)⁻¹ * q, hmem, mul_inv_cancel_left _ _⟩
  let z_fun : Γ → ℤ := fun q ↦ ∑ᶠ p : H × Fin m, ((p.1 : Γ) • u p.2).1 q
  have hz_eval : ∀ (p : H × Fin m) {q : Γ}, q ∈ Supp p →
      z_fun q = ((p.1 : Γ) • u p.2).1 q := fun p {q} hq ↦
    finsum_eq_single (fun p' : H × Fin m ↦ ((p'.1 : Γ) • u p'.2).1 q) p
      fun p' hp' ↦ hterm_zero fun hq' ↦ hp' (hSupp_unique hq' hq)
  have hz_bound : ∀ q : Γ, |(z_fun q : ℝ)| ≤ ‖intGroupRingToLpOne f‖ / 2 := fun q ↦ by
    by_cases hex : ∃ p : H × Fin m, q ∈ Supp p
    · obtain ⟨p, hq⟩ := hex; rw [hz_eval p hq]
      exact (BoundedIntSeq.abs_coe_le_supNorm _ q).trans
        (by rw [BoundedIntSeq.supNorm_smul]; exact supNorm_canonicalIntLift_le _)
    · have hz0 : z_fun q = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun p ↦ hterm_zero fun hq ↦ hex ⟨p, hq⟩
      rw [hz0]; simp [div_nonneg (norm_nonneg _) zero_le_two]
  let z_seq : BoundedIntSeq Γ := ⟨z_fun, ⟨‖intGroupRingToLpOne f‖ / 2, by
    rintro _ ⟨q, rfl⟩; exact hz_bound q⟩⟩
  have hz_norm : ‖z_seq.toLpInfty‖ ≤ ‖intGroupRingToLpOne f‖ / 2 :=
    lp.norm_le_of_forall_le (by positivity) fun q ↦ by
      simpa only [BoundedIntSeq.toLpInfty_apply, Real.norm_eq_abs] using hz_bound q
  have hz_fix : ∀ s ∈ H, s • z_seq = z_seq := fun s hs ↦ by
    ext q; rw [BoundedIntSeq.coe_smul_apply]
    let σ : H × Fin m ≃ H × Fin m :=
      Equiv.prodCongr (Equiv.mulLeft (⟨s, hs⟩ : H)) (Equiv.refl (Fin m))
    change (∑ᶠ p : H × Fin m, ((p.1 : Γ) • u p.2).1 (s⁻¹ * q)) =
      ∑ᶠ p : H × Fin m, ((p.1 : Γ) • u p.2).1 q
    rw [show (fun p : H × Fin m ↦ ((p.1 : Γ) • u p.2).1 (s⁻¹ * q)) =
      fun p : H × Fin m ↦ (((σ p).1 : Γ) • u (σ p).2).1 q by
      ext p; rw [← BoundedIntSeq.coe_smul_apply, ← mul_smul]; rfl]
    exact finsum_comp_equiv σ (f := fun p : H × Fin m ↦ ((p.1 : Γ) • u p.2).1 q)
  let y : AlgebraicSubshift f := homomorphicCoding hf z_seq
  refine ⟨y, fun i s hs ↦ (hW₁ (s • x i) (s • y) fun t ht ↦ ?_).le,
    fun s hs ↦ by dsimp only [y]; rw [← homomorphicCoding_smul, hz_fix s hs]⟩
  rw [coe_smul_algebraicSubshift_apply, coe_smul_algebraicSubshift_apply]
  have hdist1 : dist ((x i).1 (s⁻¹ * t)) ((y_hom i).1 (s⁻¹ * t)) ≤ ε₁ := by
    have hq_inv : (s⁻¹ * t)⁻¹ ∈ E i := by
      rw [mul_inv_rev, inv_inv]
      exact Finset.mul_mem_mul (Finset.inv_mem_inv (by
        simpa only [mul_one] using Finset.mul_mem_mul ht h1W₂)) hs
    have hlt := hδ₀ ((s⁻¹ * t)⁻¹ • x i) ((s⁻¹ * t)⁻¹ • y_hom i)
      ((hy_hom_shad i (s⁻¹ * t)⁻¹ hq_inv).trans (min_le_right _ _))
    simpa only [coe_smul_algebraicSubshift_apply, inv_inv, mul_one] using hlt.le
  have hdist2 : dist ((y_hom i).1 (s⁻¹ * t)) (y.1 (s⁻¹ * t)) ≤ ε₁ := by
    rw [← homomorphicCoding_canonicalIntLift hf (y_hom i)]
    have hhalf := dist_homomorphicCoding_apply_le hf hε₁_pos hW₂_tail
      (by rw [BoundedIntSeq.norm_toLpInfty]; exact supNorm_canonicalIntLift_le (y_hom i)) hz_norm
      (s⁻¹ * t) fun w hw ↦ by
        have h1W₃' : (1 : Γ) ∈ W₃⁻¹ := by simpa only [inv_one] using Finset.inv_mem_inv h1W₃
        have htw3 : t * w ∈ U₁ * W₃⁻¹ := by
          simpa only [mul_one] using Finset.mul_mem_mul (Finset.mul_mem_mul ht hw) h1W₃'
        have hU : t * w ∈ U := by
          simpa only [mul_one] using Finset.mul_mem_mul htw3 (Finset.mem_insert_self 1 _)
        have hmemU : s⁻¹ * t * w ∈ (F_sub i : Set Γ)⁻¹ * (U : Set Γ) := by
          rw [mul_assoc]; exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hs) (Finset.mem_coe.mpr hU)
        simpa only [OneMemClass.coe_one, one_smul] using
          (hz_eval (1, i) ⟨s⁻¹ * t * w, hmemU, one_smul Γ _⟩).symm
    linarith
  linarith [dist_triangle ((x i).1 (s⁻¹ * t)) ((y_hom i).1 (s⁻¹ * t)) (y.1 (s⁻¹ * t)),
    min_le_left (r₁ / 2) (1 / (2 * ‖intGroupRingToLpOne f‖))]

/-- **Specification for algebraic group actions** on the Pontryagin dual `AlgebraicPontryaginDual f`
with any compatible metric: for a countable discrete group $\Gamma$ and $f \in \mathbb{Z}\Gamma$
invertible in $\ell^1(\Gamma, \mathbb{R})$, the left $\Gamma$-action on
$X_f = \widehat{\mathbb{Z}\Gamma / \mathbb{Z}\Gamma f}$ has the group specification property. -/
theorem hasGroupSpecification_algebraicPontryaginDual_of_compatible_metric
    {Γ : Type*} [Group Γ] [Countable Γ] (f : MonoidAlgebra ℤ Γ)
    (hf : IsUnit (intGroupRingToLpOne f)) {ms : MetricSpace (AlgebraicPontryaginDual f)}
    (htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicPontryaginDual f))) :
    @HasGroupSpecification Γ (AlgebraicPontryaginDual f) _ ms.toPseudoMetricSpace _ := by
  let msSub : MetricSpace (AlgebraicSubshift f) :=
    @Topology.IsEmbedding.comapMetricSpace (AlgebraicSubshift f) (AlgebraicPontryaginDual f)
      (inferInstance : TopologicalSpace (AlgebraicSubshift f)) ms
      (algebraicPontryaginDualHomeomorph f).symm
      (by rw [htop]; exact (algebraicPontryaginDualHomeomorph f).symm.isEmbedding)
  have htopSub : msSub.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AlgebraicSubshift f)) := rfl
  have hspecSub := hasGroupSpecification_algebraicSubshift_of_compatible_metric f hf htopSub
  intro ε hε
  have hcont : @Continuous (AlgebraicSubshift f) (AlgebraicPontryaginDual f)
      msSub.toUniformSpace.toTopologicalSpace ms.toUniformSpace.toTopologicalSpace
      (algebraicPontryaginDualHomeomorph f).symm := by
    rw [htop]; exact (algebraicPontryaginDualHomeomorph f).symm.continuous
  have huc : @UniformContinuous (AlgebraicSubshift f) (AlgebraicPontryaginDual f)
      msSub.toUniformSpace ms.toUniformSpace (algebraicPontryaginDualHomeomorph f).symm :=
    @CompactSpace.uniformContinuous_of_continuous _ _ msSub.toUniformSpace ms.toUniformSpace
      (instCompactSpaceAlgebraicSubshift f) _ hcont
  obtain ⟨δ, hδ, huc'⟩ :=
    (@Metric.uniformContinuous_iff _ _ msSub.toPseudoMetricSpace ms.toPseudoMetricSpace _).mp
      huc ε hε
  obtain ⟨F, hFne, hF⟩ := hspecSub (δ / 2) (half_pos hδ)
  refine ⟨F, hFne, fun m hm F_sub H hdisj1 hdisj2 y_pts ↦ ?_⟩
  obtain ⟨x₀, hshad, hfix⟩ := hF m hm F_sub H hdisj1 hdisj2
    (fun i ↦ algebraicPontryaginDualHomeomorph f (y_pts i))
  refine ⟨(algebraicPontryaginDualHomeomorph f).symm x₀, fun i s hs ↦ ?_, fun s hs ↦ by
    rw [← algebraicPontryaginDualHomeomorph_symm_smul, hfix s hs]⟩
  have hmap : @dist _ ms.toDist ((algebraicPontryaginDualHomeomorph f).symm
      (s • algebraicPontryaginDualHomeomorph f (y_pts i)))
      ((algebraicPontryaginDualHomeomorph f).symm (s • x₀)) ≤ ε :=
    (huc' (lt_of_le_of_lt (hshad i s hs) (half_lt_self hδ))).le
  rwa [algebraicPontryaginDualHomeomorph_symm_smul, Homeomorph.symm_apply_apply,
    algebraicPontryaginDualHomeomorph_symm_smul] at hmap

/-- Canonical metrizable-metric specialization of `hasGroupSpecification_algebraicSubshift`. -/
theorem hasGroupSpecification_algebraicSubshift {Γ : Type*} [Group Γ] [Countable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f)) :
    let ms : MetricSpace (AlgebraicSubshift f) :=
      TopologicalSpace.metrizableSpaceMetric (AlgebraicSubshift f)
    @HasGroupSpecification Γ (AlgebraicSubshift f) _ ms.toPseudoMetricSpace _ :=
  hasGroupSpecification_algebraicSubshift_of_compatible_metric f hf rfl

/-- Canonical metrizable-metric specialization of `hasGroupSpecification_algebraicPontryaginDual`.
-/
theorem hasGroupSpecification_algebraicPontryaginDual {Γ : Type*} [Group Γ] [Countable Γ]
    (f : MonoidAlgebra ℤ Γ) (hf : IsUnit (intGroupRingToLpOne f)) :
    let ms : MetricSpace (AlgebraicPontryaginDual f) :=
      TopologicalSpace.metrizableSpaceMetric (AlgebraicPontryaginDual f)
    @HasGroupSpecification Γ (AlgebraicPontryaginDual f) _ ms.toPseudoMetricSpace _ :=
  hasGroupSpecification_algebraicPontryaginDual_of_compatible_metric f hf rfl

/-- Concrete intended-domain witness: for `Multiplicative ℤ` and the hyperbolic solenoid
polynomial $f = 3 - s \in \mathbb{Z}[\mathbb{Z}]$, `intGroupRingToLpOne f` is invertible in
$\ell^1(\mathbb{Z}, \mathbb{R})$ and the solenoid action has the specification property under any
compatible metric (with metrizability also witnessed). -/
theorem hasGroupSpecification_solenoid_int :
    let f : MonoidAlgebra ℤ (Multiplicative ℤ) :=
      MonoidAlgebra.single 1 3 - MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
    IsUnit (intGroupRingToLpOne f) ∧ TopologicalSpace.MetrizableSpace (AlgebraicPontryaginDual f) ∧
      ∀ {ms : MetricSpace (AlgebraicPontryaginDual f)},
        ms.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (AlgebraicPontryaginDual f)) →
        @HasGroupSpecification (Multiplicative ℤ) (AlgebraicPontryaginDual f) _
          ms.toPseudoMetricSpace _ := by
  intro f
  let _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.countable_iff.mpr inferInstance
  have hf_unit : IsUnit (intGroupRingToLpOne f) := by
    let a :=
      DiscreteConvolution.MonoidLpOneAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 / 3 : ℝ)
    have h1a : IsUnit (1 - a) := isUnit_one_sub_of_norm_lt_one (by
      rw [DiscreteConvolution.MonoidLpOneAlgebra.norm_single]; norm_num)
    have h3 : IsUnit (algebraMap ℝ
        (DiscreteConvolution.MonoidLpOneAlgebra ℝ (Multiplicative ℤ)) 3) :=
      (IsUnit.mk0 (3 : ℝ) (by norm_num)).map _
    have heq : intGroupRingToLpOne f =
        algebraMap ℝ (DiscreteConvolution.MonoidLpOneAlgebra ℝ (Multiplicative ℤ)) 3 * (1 - a) := by
      dsimp only [f, a]
      rw [map_sub, intGroupRingToLpOne_single, intGroupRingToLpOne_single, mul_sub, mul_one,
        DiscreteConvolution.MonoidLpOneAlgebra.algebraMap_eq_single,
        DiscreteConvolution.MonoidLpOneAlgebra.single_mul_single, one_mul]; norm_num
    exact heq ▸ h3.mul h1a
  exact ⟨hf_unit, inferInstance, fun htop ↦
    hasGroupSpecification_algebraicPontryaginDual_of_compatible_metric f hf_unit htop⟩

end SpecificationTheorem
end Papers.arxiv_1509_09202
