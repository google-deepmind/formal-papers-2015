module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Ramprasad Saptharishi, "An
   exponential lower bound for homogeneous depth-5 circuits over finite fields",
   arXiv:1507.00177v1, https://arxiv.org/abs/1507.00177. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1507_00177.Multilinearization

import CslibFrontier.Foundations.Data.MvPolynomial.InitialMonomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange

/-!
# Leading monomials and Nisan--Wigderson derivative overlaps

This module formalizes the combinatorial core of Appendix A of Kumar and Saptharishi
(`arXiv:1507.00177v1`):
* Leading-monomial sets $A(\alpha, \beta)$ and disjoint-shift sets $S(\alpha, \beta)$, proving
  Eq. (A.1) (`card_biUnion_Aset_le_projectedShiftedPartialsMeasure`), Lemma A.4
  (`card_biUnion_Sset_le_sum_card_Aset`), Lemma A.5 (`sum_card_Sset_eq`), and Observation A.9
  (`card_inter_Aset_le`).
* Exact derivative support and pairwise-overlap counts for `nwPoly K ι e` over any field `K`
  (`support_iteratedPDeriv_nwPoly`, `card_support_iteratedPDeriv_nwPoly`,
  `card_pairs_nwFiber_agree_le`, `inter_nwTailExp_lt_of_ne`,
  `inter_nwTailExp_lt_sub_of_same_fiber`).
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset

/-! ### Leading monomials, $A(\alpha, \beta)$, and $S(\alpha, \beta)$ (Appendix A) -/

section LeadingMonomials

variable {σ K α : Type*}

/-- `γ` is the unique `ω`-leading (maximum-weight) monomial of `P`. -/
def IsLeadingMonomial [CommSemiring K] [LinearOrder α] (ω : (σ →₀ ℕ) → α)
    (P : MvPolynomial σ K) (γ : σ →₀ ℕ) : Prop :=
  γ ∈ P.support ∧ ∀ m ∈ P.support, m ≠ γ → ω m < ω γ

/-- Every nonzero polynomial has a unique `ω`-leading monomial when `ω` is injective. -/
theorem exists_isLeadingMonomial_of_ne_zero [CommSemiring K] [LinearOrder α]
    {ω : (σ →₀ ℕ) → α} (hω : Function.Injective ω) {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ γ : σ →₀ ℕ, IsLeadingMonomial ω P γ := by
  obtain ⟨γ, hγ, hmax⟩ := Finset.exists_max_image P.support ω (MvPolynomial.support_nonempty.mpr hP)
  refine ⟨γ, hγ, fun m hm hne => lt_of_le_of_ne (hmax m hm) (fun heq => hne (hω heq))⟩

/-- Partial derivatives preserve multilinearity. -/
theorem isMultilinear_pderiv [CommSemiring K] {P : MvPolynomial σ K} (hP : IsMultilinear P)
    (v : σ) : IsMultilinear (pderiv v P) := by
  classical
  rw [isMultilinear_iff]
  intro m hm w
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hm rfl
  have hle := hP.le_one (MvPolynomial.mem_support_iff.mpr hne) w
  have hmw : m w ≤ (m + Finsupp.single (v : σ) (1 : ℕ)) w := by
    rw [Finsupp.add_apply]
    exact Nat.le_add_right _ _
  exact hmw.trans hle

/-- Iterated partial derivatives preserve multilinearity. -/
theorem isMultilinear_iteratedPDeriv [CommSemiring K] {k : ℕ} (αd : Fin k → σ)
    {P : MvPolynomial σ K} (hP : IsMultilinear P) : IsMultilinear (iteratedPDeriv αd P) := by
  induction k with
  | zero => simpa [iteratedPDeriv_zero] using hP
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply]
    exact isMultilinear_pderiv (ih (Fin.tail αd)) (αd 0)

/-- The leading-monomial contribution set $A(\alpha, \beta)$ of Appendix A: multilinear monomials
`γ` of degree `l + (d - k)` such that `γ = γ' + β` is the `ω`-leading monomial of
`multProj (monomial γ' 1 * iteratedPDeriv αd P)` for some multilinear shift `γ'` of degree `l`. -/
noncomputable def Aset [CommSemiring K] [Fintype σ] [LinearOrder α] (ω : (σ →₀ ℕ) → α)
    (P : MvPolynomial σ K) {k : ℕ} (l : ℕ) (αd : Fin k → σ) (β : σ →₀ ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (((Finset.univ : Finset σ).powersetCard l).filter fun S =>
    IsLeadingMonomial ω (multProj (monomial (finsetExp S) 1 * iteratedPDeriv αd P))
      (finsetExp S + β)).image fun S => finsetExp S + β

/-- Membership characterization of `Aset`. -/
theorem mem_Aset_iff [CommSemiring K] [Fintype σ] [LinearOrder α] (ω : (σ →₀ ℕ) → α)
    (P : MvPolynomial σ K) {k : ℕ} (l : ℕ) (αd : Fin k → σ) (β γ : σ →₀ ℕ) :
    γ ∈ Aset ω P l αd β ↔ ∃ S : Finset σ, S.card = l ∧
      IsLeadingMonomial ω (multProj (monomial (finsetExp S) 1 * iteratedPDeriv αd P)) γ ∧
      finsetExp S + β = γ := by
  classical
  simp only [Aset, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨S, ⟨hcard, hlm⟩, rfl⟩
    exact ⟨S, hcard, hlm, rfl⟩
  · rintro ⟨S, hcard, hlm, rfl⟩
    exact ⟨S, ⟨hcard, hlm⟩, rfl⟩

/-- The disjoint-shift set $S(\alpha, \beta)$ of Appendix A: all `l`-element variable subsets
disjoint from `β.support`. -/
def Sset [Fintype σ] [DecidableEq σ] (l : ℕ) (β : σ →₀ ℕ) : Finset (Finset σ) :=
  ((Finset.univ : Finset σ).powersetCard l).filter fun S => Disjoint S β.support

/-- `Sset l β` equals `(Finset.univ \ β.support).powersetCard l`. -/
theorem Sset_eq_powersetCard_sdiff [Fintype σ] [DecidableEq σ] (l : ℕ) (β : σ →₀ ℕ) :
    Sset l β = (Finset.univ \ β.support).powersetCard l := by
  ext S
  simp only [Sset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.subset_sdiff]
  exact and_comm

/-- Cardinality of `Sset l β`. -/
theorem card_Sset [Fintype σ] [DecidableEq σ] (l : ℕ) (β : σ →₀ ℕ) :
    (Sset l β).card = (Fintype.card σ - β.support.card).choose l := by
  rw [Sset_eq_powersetCard_sdiff, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ]

/-- **Eq. (A.1)** (`main.tex:862`): the number of distinct leading monomials across any family of
derivatives `Δ` lower bounds $\Gamma^{\mathrm{PSD}}_{k,\ell}(P)$. -/
theorem card_biUnion_Aset_le_projectedShiftedPartialsMeasure [Field K] [Fintype σ] [DecidableEq σ]
    [LinearOrder α] (ω : (σ →₀ ℕ) → α) {k : ℕ} (l : ℕ) (P : MvPolynomial σ K)
    (Δ : Finset (Fin k → σ)) :
    (Δ.biUnion fun αd => (iteratedPDeriv αd P).support.biUnion fun β => Aset ω P l αd β).card ≤
      projectedShiftedPartialsMeasure k l P := by
  classical
  set U := Δ.biUnion fun αd => (iteratedPDeriv αd P).support.biUnion fun β => Aset ω P l αd β
  have hex : ∀ γ : U, ∃ (αd : Fin k → σ) (S : Finset σ), S.card = l ∧
      IsLeadingMonomial ω (multProj (monomial (finsetExp S) 1 * iteratedPDeriv αd P)) γ.1 := by
    intro γ
    obtain ⟨αd, _, h1⟩ := Finset.mem_biUnion.mp γ.2
    obtain ⟨β, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨S, hcard, hlm, _⟩ := (mem_Aset_iff ω P l αd β γ.1).mp h2
    exact ⟨αd, S, hcard, hlm⟩
  choose αd S hScard hlm using hex
  let v : U → MvPolynomial σ K := fun γ =>
    multProj (monomial (finsetExp (S γ)) 1 * iteratedPDeriv (αd γ) P)
  have hli : LinearIndependent K v := by
    refine MvPolynomial.linearIndependent_of_initial_monomial (fun μ => OrderDual.toDual (ω μ))
      (b := fun γ : U => γ.1) Subtype.val_injective ?_ ?_
    · intro γ
      exact MvPolynomial.mem_support_iff.mp (hlm γ).1
    · intro γ m hm hne
      exact (hlm γ).2 m hm hne
  let M := Submodule.map (multProj (σ := σ) (K := K)) (shiftedPartialsSpace k l P)
  have hv_mem : ∀ γ : U, v γ ∈ M := by
    intro γ
    refine ⟨monomial (finsetExp (S γ)) 1 * iteratedPDeriv (αd γ) P, ?_, rfl⟩
    rw [shiftedPartialsSpace_eq_span]
    exact Submodule.subset_span ⟨finsetExp (S γ), αd γ, by rw [finsetExp_sum, hScard γ], rfl⟩
  let vM : U → M := fun γ => ⟨v γ, hv_mem γ⟩
  have hliM : LinearIndependent K vM := LinearIndependent.of_comp M.subtype hli
  have _ : FiniteDimensional K (LinearMap.range (multProj (σ := σ) (K := K))) :=
    finiteDimensional_range_multProj
  have hfinM : FiniteDimensional K M :=
    Submodule.finiteDimensional_of_le (show M ≤ LinearMap.range (multProj (σ := σ) (K := K)) by
      rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
  rw [projectedShiftedPartialsMeasure_eq]
  simpa [Fintype.card_coe] using hliM.fintype_card_le_finrank

/-- **Lemma A.4** (`main.tex:907-912`): for any multilinear polynomial `P` and derivative `αd`,
`∑_{β ∈ supp(∂_{αd} P)} |A(αd, β)| ≥ |⋃_{β ∈ supp(∂_{αd} P)} S(αd, β)|`. -/
theorem card_biUnion_Sset_le_sum_card_Aset [CommSemiring K] [Fintype σ] [DecidableEq σ]
    [LinearOrder α] {ω : (σ →₀ ℕ) → α} (hω : Function.Injective ω)
    {k : ℕ} (l : ℕ) {P : MvPolynomial σ K} (hP : IsMultilinear P) (αd : Fin k → σ) :
    ((iteratedPDeriv αd P).support.biUnion (Sset l)).card ≤
      ∑ β ∈ (iteratedPDeriv αd P).support, (Aset ω P l αd β).card := by
  classical
  set D := iteratedPDeriv αd P
  have hD_mult : IsMultilinear D := isMultilinear_iteratedPDeriv αd hP
  have hmap_ex : ∀ S ∈ D.support.biUnion (Sset l),
      ∃ p : (σ →₀ ℕ) × (σ →₀ ℕ),
        p.1 ∈ D.support ∧ p.2 ∈ Aset ω P l αd p.1 ∧ finsetExp S + p.1 = p.2 := by
    intro S hS
    obtain ⟨β₀, hβ₀, hSβ₀⟩ := Finset.mem_biUnion.mp hS
    rw [Sset, Finset.mem_filter, Finset.mem_powersetCard] at hSβ₀
    have hScard : S.card = l := hSβ₀.1.2
    have hdisj : Disjoint S β₀.support := hSβ₀.2
    have hmult0 : ∀ v, (finsetExp S + β₀) v ≤ 1 := by
      intro v
      rw [Finsupp.add_apply, finsetExp_apply]
      by_cases hv : v ∈ S
      · have hnot : v ∉ β₀.support := Finset.disjoint_left.mp hdisj hv
        rw [Finsupp.notMem_support_iff.mp hnot]
        simp [hv]
      · simp [hv, hD_mult.le_one hβ₀ v]
    have hcoeff0 : (multProj (monomial (finsetExp S) 1 * D)).coeff (finsetExp S + β₀) ≠ 0 := by
      rw [coeff_multProj_of_le_one _ hmult0, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hβ₀
    have hne : multProj (monomial (finsetExp S) 1 * D) ≠ 0 := fun h0 => by
      rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff0; exact hcoeff0 rfl
    obtain ⟨γ, hγ⟩ := exists_isLeadingMonomial_of_ne_zero hω hne
    have hγ_supp : γ ∈ (monomial (finsetExp S) 1 * D).support := by
      have h1 := MvPolynomial.mem_support_iff.mp hγ.1
      have hml := (isMultilinear_multProj _).le_one hγ.1
      rw [coeff_multProj_of_le_one _ hml] at h1
      exact MvPolynomial.mem_support_iff.mpr h1
    obtain ⟨m₁, hm₁, β, hβ, hsum⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγ_supp)
    have hm₁_eq : m₁ = finsetExp S :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
    subst hm₁_eq
    refine ⟨(β, γ), hβ, (mem_Aset_iff ω P l αd β γ).mpr ⟨S, hScard, hγ, hsum⟩, hsum⟩
  choose φ hφ1 hφ2 hφeq using hmap_ex
  -- Inject into `D.support.sigma (Aset ω P l αd)` whose cardinality is `∑ β, |Aset ω P l αd β|`.
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun S => if h : S ∈ D.support.biUnion (Sset l) then ⟨(φ S h).1, (φ S h).2⟩ else ⟨0, 0⟩) ?_ ?_
  · intro S hS
    have hS' : S ∈ D.support.biUnion (Sset l) := Finset.mem_coe.mp hS
    simp only [hS', ↓reduceDIte, Finset.mem_coe, Finset.mem_sigma]
    exact ⟨hφ1 S hS', hφ2 S hS'⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hS₁' : S₁ ∈ D.support.biUnion (Sset l) := Finset.mem_coe.mp hS₁
    have hS₂' : S₂ ∈ D.support.biUnion (Sset l) := Finset.mem_coe.mp hS₂
    simp only [hS₁', hS₂', ↓reduceDIte] at hEq
    have hfst : (φ S₁ hS₁').1 = (φ S₂ hS₂').1 := congrArg Sigma.fst hEq
    have hsnd : (φ S₁ hS₁').2 = (φ S₂ hS₂').2 := eq_of_heq (Sigma.mk.inj hEq).2
    have hadd : finsetExp S₁ + (φ S₁ hS₁').1 = finsetExp S₂ + (φ S₁ hS₁').1 := by
      rw [hφeq S₁ hS₁', hsnd, ← hφeq S₂ hS₂', hfst]
    exact finsetExp_injective (add_right_cancel hadd)

/-- **Lemma A.5** (`main.tex:935-939`): if every `β ∈ supp(∂_{αd} P)` has support cardinality `r`,
then `∑_{β} |S(αd, β)| = |supp(∂_{αd} P)| * choose (n - r) l`. -/
theorem sum_card_Sset_eq [CommSemiring K] [Fintype σ] [DecidableEq σ] {k r : ℕ} (l : ℕ)
    (P : MvPolynomial σ K) (αd : Fin k → σ)
    (hcard : ∀ β ∈ (iteratedPDeriv αd P).support, β.support.card = r) :
    ∑ β ∈ (iteratedPDeriv αd P).support, (Sset l β).card =
      (iteratedPDeriv αd P).support.card * (Fintype.card σ - r).choose l := by
  have hterm : ∀ β ∈ (iteratedPDeriv αd P).support,
      (Sset l β).card = (Fintype.card σ - r).choose l := fun β hβ => by
    rw [card_Sset, hcard β hβ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- **Observation A.9** (`main.tex:1039-1044`): for multilinear homogeneous `P` of degree `d`, if
`β ∈ supp(∂_{αd} P)` and `β' ∈ supp(∂_{αd'} P)` have `t = |β.support ∩ β'.support|`, then
`|A(αd, β) ∩ A(αd', β')| ≤ choose (n - (2*(d - k) - t)) (l + (d - k) - (2*(d - k) - t))`. -/
theorem card_inter_Aset_le [CommSemiring K] [Fintype σ] [DecidableEq σ] [LinearOrder α]
    (ω : (σ →₀ ℕ) → α) {k d : ℕ} (l : ℕ) {P : MvPolynomial σ K}
    (hPhom : P.IsHomogeneous d) (hPmult : IsMultilinear P)
    (αd αd' : Fin k → σ) {β β' : σ →₀ ℕ}
    (hβ : β ∈ (iteratedPDeriv αd P).support) (hβ' : β' ∈ (iteratedPDeriv αd' P).support) :
    (Aset ω P l αd β ∩ Aset ω P l αd' β').card ≤
      (Fintype.card σ - (2 * (d - k) - (β.support ∩ β'.support).card)).choose
        (l + (d - k) - (2 * (d - k) - (β.support ∩ β'.support).card)) := by
  classical
  have hβ_card : β.support.card = d - k := by
    have hhom := isHomogeneous_iteratedPDeriv αd hPhom (MvPolynomial.mem_support_iff.mp hβ)
    rw [Finsupp.weight_apply] at hhom
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hhom
    have hml := (isMultilinear_iteratedPDeriv αd hPmult).le_one hβ
    have hfs := finsetExp_sum β.support
    rw [← eq_finsetExp_of_le_one hml] at hfs
    exact hfs.symm.trans hhom
  have hβ'_card : β'.support.card = d - k := by
    have hhom := isHomogeneous_iteratedPDeriv αd' hPhom (MvPolynomial.mem_support_iff.mp hβ')
    rw [Finsupp.weight_apply] at hhom
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hhom
    have hml := (isMultilinear_iteratedPDeriv αd' hPmult).le_one hβ'
    have hfs := finsetExp_sum β'.support
    rw [← eq_finsetExp_of_le_one hml] at hfs
    exact hfs.symm.trans hhom
  have hunion_card : (β.support ∪ β'.support).card =
      2 * (d - k) - (β.support ∩ β'.support).card := by
    have h := Finset.card_union_add_card_inter β.support β'.support
    omega
  set U := β.support ∪ β'.support
  have htarget : ((Finset.univ \ U).powersetCard (l + (d - k) - U.card)).card =
      (Fintype.card σ - (2 * (d - k) - (β.support ∩ β'.support).card)).choose
        (l + (d - k) - (2 * (d - k) - (β.support ∩ β'.support).card)) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      hunion_card]
  rw [← htarget]
  refine Finset.card_le_card_of_injOn (fun γ => γ.support \ U) ?_ ?_
  · intro γ hγ
    rw [Finset.mem_coe, Finset.mem_inter] at hγ
    obtain ⟨S₁, hS₁card, hlm₁, hsum₁⟩ := (mem_Aset_iff ω P l αd β γ).mp hγ.1
    obtain ⟨S₂, _, _, hsum₂⟩ := (mem_Aset_iff ω P l αd' β' γ).mp hγ.2
    have hγ_mult : ∀ v, γ v ≤ 1 := (isMultilinear_multProj _).le_one hlm₁.1
    have hsub1 : β.support ⊆ γ.support := by
      intro v hv
      rw [Finsupp.mem_support_iff] at hv ⊢
      rw [← hsum₁, Finsupp.add_apply]
      omega
    have hsub2 : β'.support ⊆ γ.support := by
      intro v hv
      rw [Finsupp.mem_support_iff] at hv ⊢
      rw [← hsum₂, Finsupp.add_apply]
      omega
    have hUsub : U ⊆ γ.support := Finset.union_subset hsub1 hsub2
    have hγ_card : γ.support.card = l + (d - k) := by
      have h1 := finsetExp_sum γ.support
      rw [← eq_finsetExp_of_le_one hγ_mult] at h1
      have h2 : γ.sum (fun _ e => e) = l + (d - k) := by
        rw [← hsum₁, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), finsetExp_sum,
          hS₁card]
        have h3 := finsetExp_sum β.support
        rw [← eq_finsetExp_of_le_one ((isMultilinear_iteratedPDeriv αd hPmult).le_one hβ)] at h3
        omega
      omega
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub, hγ_card]
  · intro γ₁ hγ₁ γ₂ hγ₂ hEq
    rw [Finset.mem_coe, Finset.mem_inter] at hγ₁ hγ₂
    obtain ⟨_, _, hlm₁, hsum₁⟩ := (mem_Aset_iff ω P l αd β γ₁).mp hγ₁.1
    obtain ⟨_, _, _, hsum₁'⟩ := (mem_Aset_iff ω P l αd' β' γ₁).mp hγ₁.2
    obtain ⟨_, _, hlm₂, hsum₂⟩ := (mem_Aset_iff ω P l αd β γ₂).mp hγ₂.1
    obtain ⟨_, _, _, hsum₂'⟩ := (mem_Aset_iff ω P l αd' β' γ₂).mp hγ₂.2
    have hU1 : U ⊆ γ₁.support := Finset.union_subset
      (fun v hv => by rw [Finsupp.mem_support_iff] at hv ⊢; rw [← hsum₁, Finsupp.add_apply]; omega)
      (fun v hv => by rw [Finsupp.mem_support_iff] at hv ⊢; rw [← hsum₁', Finsupp.add_apply]; omega)
    have hU2 : U ⊆ γ₂.support := Finset.union_subset
      (fun v hv => by rw [Finsupp.mem_support_iff] at hv ⊢; rw [← hsum₂, Finsupp.add_apply]; omega)
      (fun v hv => by rw [Finsupp.mem_support_iff] at hv ⊢; rw [← hsum₂', Finsupp.add_apply]; omega)
    have hsupp_eq : γ₁.support = γ₂.support := by
      dsimp only at hEq
      rw [← Finset.sdiff_union_of_subset hU1, ← Finset.sdiff_union_of_subset hU2, hEq]
    rw [eq_finsetExp_of_le_one ((isMultilinear_multProj _).le_one hlm₁.1),
      eq_finsetExp_of_le_one ((isMultilinear_multProj _).le_one hlm₂.1), hsupp_eq]

end LeadingMonomials

/-! ### Derivatives and overlap counts for `nwPoly` -/

section NWDerivatives

variable {K E : Type*}

/-- Derivative index picking one variable `(j, a j)` from each of the first `k` rows. -/
def nwDerivIdx {d k : ℕ} (hkd : k ≤ d) (a : Fin k → E) : Fin k → Fin d × E :=
  fun j => (Fin.castLE hkd j, a j)

/-- Fiber of degree-`< e` polynomials over `E` matching `a : Fin k → E` on the first `k` points. -/
noncomputable def nwFiber [Field E] [Fintype E] [DecidableEq E] {d k : ℕ} (e : ℕ) (ι : Fin d ↪ E)
    (hkd : k ≤ d) (a : Fin k → E) : Finset (Fin e → E) :=
  Finset.univ.filter fun c : Fin e → E =>
    ∀ j : Fin k, (coeffToPoly c).eval (ι (Fin.castLE hkd j)) = a j

/-- Membership characterization of `nwFiber`. -/
theorem mem_nwFiber_iff [Field E] [Fintype E] [DecidableEq E] {d k : ℕ} (e : ℕ) (ι : Fin d ↪ E)
    (hkd : k ≤ d) (a : Fin k → E) (c : Fin e → E) :
    c ∈ nwFiber e ι hkd a ↔ ∀ j : Fin k, (coeffToPoly c).eval (ι (Fin.castLE hkd j)) = a j := by
  simp [nwFiber]

/-- Tail exponent vector of `nwMonomial` on rows `i ≥ k`. -/
noncomputable def nwTailExp [Field E] [DecidableEq E] {d e : ℕ} (k : ℕ) (ι : Fin d ↪ E)
    (c : Fin e → E) : (Fin d × E) →₀ ℕ :=
  finsetExp ((Finset.univ.filter fun i : Fin d => k ≤ (i : ℕ)).image
    fun i => (i, (coeffToPoly c).eval (ι i)))

/-- Support characterization of `nwTailExp`. -/
theorem mem_nwTailExp_support_iff [Field E] [DecidableEq E] {d e : ℕ} (k : ℕ) (ι : Fin d ↪ E)
    (c : Fin e → E) (v : Fin d × E) :
    v ∈ (nwTailExp k ι c).support ↔ k ≤ (v.1 : ℕ) ∧ (coeffToPoly c).eval (ι v.1) = v.2 := by
  rw [nwTailExp, Finsupp.mem_support_iff, finsetExp_apply]
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases v with ⟨i', u⟩
    have h1 : i = i' := (Prod.mk.inj heq).1
    subst h1
    exact ⟨hi, (Prod.mk.inj heq).2⟩
  · rintro ⟨hi, hev⟩
    exact ⟨v.1, hi, Prod.ext rfl hev⟩

/-- Number of degree-`< e` polynomials matching `val` on any subset `S ⊆ Fin d` is at most
`m ^ (e - |S|)` (and equals `m ^ (e - |S|)` whenever `|S| ≤ e`). -/
theorem card_eval_eq_on_subset_le [Field E] [Fintype E] [DecidableEq E] {d e : ℕ}
    (ι : Fin d ↪ E) (S : Finset (Fin d)) (val : Fin d → E) :
    (Finset.univ.filter fun c : Fin e → E =>
      ∀ i ∈ S, (coeffToPoly c).eval (ι i) = val i).card ≤ (Fintype.card E) ^ (e - S.card) := by
  classical
  by_cases hSe : S.card ≤ e
  · let ev : (Fin e → E) →ₗ[E] (S → E) :=
      { toFun := fun c i => (coeffToPoly c).eval (ι i.1)
        map_add' := fun c₁ c₂ => funext fun i => by
          simp only [eval_coeffToPoly, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => funext fun i => by
          simp only [eval_coeffToPoly, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            Finset.mul_sum] }
    have hsurj : Function.Surjective ev := by
      intro y
      let p : Polynomial E := Lagrange.interpolate S ι (fun i => if h : i ∈ S then y ⟨i, h⟩ else 0)
      have hinj : Set.InjOn ι (S : Set (Fin d)) := fun _ _ _ _ h => ι.injective h
      have hdeg : p.degree < (S.card : WithBot ℕ) := Lagrange.degree_interpolate_lt _ hinj
      let c : Fin e → E := fun j => p.coeff (j : ℕ)
      have hp_eq : coeffToPoly c = p := by
        ext j
        rw [coeff_coeffToPoly]
        split_ifs with hj
        · rfl
        · symm
          refine Polynomial.coeff_eq_zero_of_degree_lt ?_
          exact hdeg.trans_le (by exact_mod_cast (by omega : S.card ≤ j))
      refine ⟨c, funext fun i => ?_⟩
      change (coeffToPoly c).eval (ι i.1) = y i
      rw [hp_eq, Lagrange.eval_interpolate_at_node _ hinj i.2]
      simp [i.2]
    obtain ⟨c₀, hc₀⟩ := hsurj (fun i => val i.1)
    have hcard_eq : (Finset.univ.filter fun c : Fin e → E =>
        ∀ i ∈ S, (coeffToPoly c).eval (ι i) = val i).card = Fintype.card (LinearMap.ker ev) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun c hc => (⟨c - c₀, by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        funext i
        have h1 := (Finset.mem_filter.mp hc).2 i.1 i.2
        have h2 := congrFun hc₀ i
        exact h1.trans h2.symm⟩ : LinearMap.ker ev)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ _ c₂ _ h; exact sub_left_injective (congrArg Subtype.val h)
      · intro k _
        refine ⟨c₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩,
          Subtype.ext (by simp)⟩
        have h1 : ev (c₀ + k.1) ⟨i, hi⟩ = ev c₀ ⟨i, hi⟩ := by
          rw [map_add, Pi.add_apply, LinearMap.mem_ker.mp k.2, Pi.zero_apply, add_zero]
        exact h1.trans (congrFun hc₀ ⟨i, hi⟩)
    have hker_dim : Module.finrank E (LinearMap.ker ev) = e - S.card := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev
      have htop : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [htop, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
        Fintype.card_coe] at hrn
      omega
    let b := Module.finBasis E (LinearMap.ker ev)
    have hcard_ker : Fintype.card (LinearMap.ker ev) =
        (Fintype.card E) ^ (Module.finrank E (LinearMap.ker ev)) := by
      rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
    rw [hcard_eq, hcard_ker, hker_dim]
  · have hsub0 : e - S.card = 0 := by omega
    rw [hsub0, pow_zero, Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    by_contra hne
    have hlt := card_agree_lt_of_ne hne (S.image ι)
    have hfilt : (S.image ι).filter
        (fun a => (coeffToPoly c₁).eval a = (coeffToPoly c₂).eval a) = S.image ι := by
      rw [Finset.filter_eq_self]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact ((Finset.mem_filter.mp hc₁).2 i hi).trans ((Finset.mem_filter.mp hc₂).2 i hi).symm
    rw [hfilt, Finset.card_image_of_injective _ ι.injective] at hlt
    omega

/-- Exact fiber cardinality `|nwFiber e ι hkd a| = m^(e - k)` whenever `k ≤ e ≤ d`. -/
theorem card_nwFiber_eq [Field E] [Fintype E] [DecidableEq E] {d k : ℕ} (e : ℕ) (ι : Fin d ↪ E)
    (hke : k ≤ e) (hed : e ≤ d) (a : Fin k → E) :
    (nwFiber e ι (hke.trans hed) a).card = (Fintype.card E) ^ (e - k) := by
  classical
  let ev : (Fin e → E) →ₗ[E] (Fin k → E) :=
    { toFun := fun c j => (coeffToPoly c).eval (ι (Fin.castLE (hke.trans hed) j))
      map_add' := fun c₁ c₂ => funext fun j => by
        simp only [eval_coeffToPoly, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => funext fun j => by
        simp only [eval_coeffToPoly, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          Finset.mul_sum] }
  have hsurj : Function.Surjective ev := by
    intro y
    let v : Fin k → E := fun j => ι (Fin.castLE (hke.trans hed) j)
    have hinj : Set.InjOn v ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := fun j₁ _ j₂ _ h =>
      Fin.ext (by simpa [v] using congrArg Fin.val (ι.injective h))
    let p : Polynomial E := Lagrange.interpolate Finset.univ v y
    have hdeg : p.degree < (k : WithBot ℕ) := by
      dsimp only [p]
      simpa using Lagrange.degree_interpolate_lt y hinj
    let c : Fin e → E := fun j => p.coeff (j : ℕ)
    have hp_eq : coeffToPoly c = p := by
      ext j
      rw [coeff_coeffToPoly]
      split_ifs with hj
      · rfl
      · symm
        refine Polynomial.coeff_eq_zero_of_degree_lt ?_
        exact hdeg.trans_le (by exact_mod_cast (by omega : k ≤ j))
    refine ⟨c, funext fun j => ?_⟩
    change (coeffToPoly c).eval (v j) = y j
    rw [hp_eq, Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ j)]
  obtain ⟨c₀, hc₀⟩ := hsurj a
  have hcard_eq : (nwFiber e ι (hke.trans hed) a).card = Fintype.card (LinearMap.ker ev) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c hc => (⟨c - c₀, by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      funext j
      rw [mem_nwFiber_iff] at hc
      exact (hc j).trans (congrFun hc₀ j).symm⟩ : LinearMap.ker ev)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ h; exact sub_left_injective (congrArg Subtype.val h)
    · intro x _
      refine ⟨c₀ + x.1, ?_, Subtype.ext (by simp)⟩
      rw [mem_nwFiber_iff]
      intro j
      have h1 : ev (c₀ + x.1) j = ev c₀ j := by
        rw [map_add, Pi.add_apply, LinearMap.mem_ker.mp x.2, Pi.zero_apply, add_zero]
      exact h1.trans (congrFun hc₀ j)
  have hker_dim : Module.finrank E (LinearMap.ker ev) = e - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    have htop : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin] at hrn
    omega
  let b := Module.finBasis E (LinearMap.ker ev)
  have hcard_ker : Fintype.card (LinearMap.ker ev) =
      (Fintype.card E) ^ (Module.finrank E (LinearMap.ker ev)) := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  rw [hcard_eq, hcard_ker, hker_dim]

private theorem nwMonomial_eq_prod [CommSemiring K] [Field E] {d e : ℕ} (ι : Fin d ↪ E)
    (c : Fin e → E) :
    nwMonomial K ι c =
      ∏ i : Fin d, (X (i, (coeffToPoly c).eval (ι i)) : MvPolynomial (Fin d × E) K) := by
  classical
  rw [nwMonomial_eq_monomial_nwExp]
  have hprod : (∏ i : Fin d, (X (i, (coeffToPoly c).eval (ι i)) : MvPolynomial (Fin d × E) K)) =
      monomial (finsetExp (Finset.univ.image fun i : Fin d =>
        (i, (coeffToPoly c).eval (ι i)))) 1 := by
    rw [← prod_X_eq_monomial_finsetExp, Finset.prod_image]
    intro i _ j _ h
    exact (Prod.mk.inj h).1
  rw [hprod]
  refine congrArg (fun μ => monomial μ (1 : K)) ?_
  ext v
  rw [nwExp_apply, finsetExp_apply]
  have hmem : v ∈ Finset.univ.image (fun i : Fin d => (i, (coeffToPoly c).eval (ι i))) ↔
      (coeffToPoly c).eval (ι v.1) = v.2 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, hi⟩
      rcases v with ⟨i', u⟩
      have h1 : i = i' := (Prod.mk.inj hi).1
      subst h1
      exact (Prod.mk.inj hi).2
    · intro h
      exact ⟨v.1, Finset.mem_univ _, Prod.ext rfl h⟩
  by_cases hp : (coeffToPoly c).eval (ι v.1) = v.2 <;> simp [hmem, hp]

private theorem nwPoly_eq_sum_of_le [CommSemiring K] [Field E] [Fintype E] {d e : ℕ}
    (ι : Fin d ↪ E) (hed : e ≤ d) :
    nwPoly K ι e = ∑ c : Fin e → E, nwMonomial K ι c := by
  classical
  ext μ
  rw [MvPolynomial.coeff_sum]
  simp_rw [nwMonomial_eq_monomial_nwExp, MvPolynomial.coeff_monomial]
  by_cases hex : ∃ c : Fin e → E, nwExp ι c = μ
  · obtain ⟨c, rfl⟩ := hex
    rw [coeff_nwPoly_of_eq K ι hed c, Finset.sum_eq_single c]
    · simp
    · intro c' _ hne
      exact ite_eq_right (fun h => hne (nwExp_injective ι hed h))
    · intro h; exact absurd (Finset.mem_univ c) h
  · rw [coeff_nwPoly_of_not_exists K ι hex]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    exact ite_eq_right (fun h => hex ⟨c, h⟩)

private theorem iteratedPDeriv_nwMonomial [CommSemiring K] [Field E] [DecidableEq E] {d k e : ℕ}
    (ι : Fin d ↪ E) (hkd : k ≤ d) (a : Fin k → E) (c : Fin e → E) :
    iteratedPDeriv (nwDerivIdx hkd a) (nwMonomial K ι c) =
      if ∀ j : Fin k, (coeffToPoly c).eval (ι (Fin.castLE hkd j)) = a j then
        monomial (nwTailExp k ι c) 1 else 0 := by
  have hgen : ∀ (r : ℕ) (hrk : r ≤ k),
      iteratedPDeriv (fun j : Fin r => (Fin.castLE (hrk.trans hkd) j, a (Fin.castLE hrk j)))
        (nwMonomial K ι c) =
        if ∀ j : Fin r, (coeffToPoly c).eval (ι (Fin.castLE (hrk.trans hkd) j)) =
            a (Fin.castLE hrk j) then
          ∏ i ∈ Finset.univ.filter (fun i : Fin d => r ≤ (i : ℕ)),
            (X (i, (coeffToPoly c).eval (ι i)) : MvPolynomial (Fin d × E) K)
        else 0 := by
    intro r
    induction r with
    | zero =>
      intro hrk
      rw [iteratedPDeriv_zero, one_apply_eq_self, nwMonomial_eq_prod]
      have hall : ∀ j : Fin 0, (coeffToPoly c).eval (ι (Fin.castLE (hrk.trans hkd) j)) =
          a (Fin.castLE hrk j) := fun j => Fin.elim0 j
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      have hfilt : Finset.univ.filter (fun i : Fin d => 0 ≤ (i : ℕ)) = Finset.univ := by
        ext i; simp
      rw [hfilt]
    | succ r ih =>
      intro hrk
      have hsplit : iteratedPDeriv
            (fun j : Fin (r + 1) => (Fin.castLE (hrk.trans hkd) j, a (Fin.castLE hrk j)))
            (nwMonomial K ι c) =
          pderiv (Fin.castLE (hrk.trans hkd) (Fin.last r), a (Fin.castLE hrk (Fin.last r)))
            (iteratedPDeriv
              (fun j : Fin r =>
                (Fin.castLE ((Nat.le_of_succ_le hrk).trans hkd) j,
                  a (Fin.castLE (Nat.le_of_succ_le hrk) j)))
              (nwMonomial K ι c)) := by
        have hsnoc : ∀ {m : ℕ} (β : Fin m → Fin d × E) (v : Fin d × E)
            (F : MvPolynomial (Fin d × E) K),
            iteratedPDeriv (Fin.snoc (α := fun _ => Fin d × E) β v) F =
              pderiv v (iteratedPDeriv β F) := by
          intro m
          induction m with
          | zero =>
            intro β v F
            rw [iteratedPDeriv_succ_apply, iteratedPDeriv_zero, one_apply_eq_self]
            simp [Fin.snoc]
          | succ m ihm =>
            intro β v F
            have htail : Fin.tail (Fin.snoc (α := fun _ => Fin d × E) β v) =
                Fin.snoc (α := fun _ => Fin d × E) (Fin.tail β) v := by
              funext j
              refine Fin.lastCases ?_ ?_ j
              · simp [Fin.tail, Fin.snoc]
              · intro i
                simp only [Fin.tail, Fin.snoc_castSucc]
                rw [show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc]
            have h0 : Fin.snoc (α := fun _ => Fin d × E) β v 0 = β 0 := by simp [Fin.snoc]
            rw [iteratedPDeriv_succ_apply, h0, htail, ihm, pderiv_comm,
              ← iteratedPDeriv_succ_apply]
        have hfun : (fun j : Fin (r + 1) => (Fin.castLE (hrk.trans hkd) j, a (Fin.castLE hrk j))) =
            Fin.snoc (α := fun _ => Fin d × E)
              (fun j : Fin r =>
                (Fin.castLE ((Nat.le_of_succ_le hrk).trans hkd) j,
                  a (Fin.castLE (Nat.le_of_succ_le hrk) j)))
              (Fin.castLE (hrk.trans hkd) (Fin.last r), a (Fin.castLE hrk (Fin.last r))) := by
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc, Fin.castLE]
        rw [hfun, hsnoc]
      rw [hsplit, ih (Nat.le_of_succ_le hrk)]
      by_cases hprev : ∀ j : Fin r,
          (coeffToPoly c).eval (ι (Fin.castLE ((Nat.le_of_succ_le hrk).trans hkd) j)) =
            a (Fin.castLE (Nat.le_of_succ_le hrk) j)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hprev)]
        set i₀ : Fin d := Fin.castLE (hrk.trans hkd) (Fin.last r)
        set u₀ : E := a (Fin.castLE hrk (Fin.last r))
        have hi₀_val : (i₀ : ℕ) = r := by simp [i₀]
        have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin d => r ≤ (i : ℕ)) := by
          simp [hi₀_val]
        have herase : (Finset.univ.filter (fun i : Fin d => r ≤ (i : ℕ))).erase i₀ =
            Finset.univ.filter (fun i : Fin d => r + 1 ≤ (i : ℕ)) := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff, hi₀_val]
          omega
        rw [← Finset.mul_prod_erase _ _ hi₀_mem, herase, Derivation.leibniz, smul_eq_mul,
          smul_eq_mul]
        have htail0 : pderiv (i₀, u₀)
            (∏ i ∈ Finset.univ.filter (fun i : Fin d => r + 1 ≤ (i : ℕ)),
              (X (i, (coeffToPoly c).eval (ι i)) : MvPolynomial (Fin d × E) K)) = 0 := by
          have hgen0 : ∀ s : Finset (Fin d), (∀ i ∈ s, i ≠ i₀) →
              pderiv (i₀, u₀) (∏ i ∈ s, (X (i, (coeffToPoly c).eval (ι i)) :
                MvPolynomial (Fin d × E) K)) = 0 := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ihs =>
              rw [Finset.prod_insert hx, Derivation.leibniz,
                ihs (fun i hi => hs i (Finset.mem_insert_of_mem hi)), smul_zero, zero_add]
              have hne : (x, (coeffToPoly c).eval (ι x)) ≠ (i₀, u₀) := fun h =>
                hs x (Finset.mem_insert_self x s) (Prod.mk.inj h).1
              rw [pderiv_X, Pi.single_eq_of_ne hne, smul_zero]
          refine hgen0 _ fun i hi => ?_
          have hge := (Finset.mem_filter.mp hi).2
          intro heq
          have : (i : ℕ) = r := by rw [heq, hi₀_val]
          omega
        rw [htail0, mul_zero, zero_add, pderiv_X, Pi.single_apply]
        by_cases hlast : (coeffToPoly c).eval (ι i₀) = u₀
        · have hall : ∀ j : Fin (r + 1),
              (coeffToPoly c).eval (ι (Fin.castLE (hrk.trans hkd) j)) = a (Fin.castLE hrk j) := by
            intro j
            refine Fin.lastCases hlast (fun j' => hprev j') j
          rw [ite_eq_left_of_eq_true _ _ (eq_true hall), hlast]
          simp
        · have hnot : ¬ ∀ j : Fin (r + 1),
              (coeffToPoly c).eval (ι (Fin.castLE (hrk.trans hkd) j)) = a (Fin.castLE hrk j) :=
            fun h => hlast (h (Fin.last r))
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          simp [hlast]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hprev), map_zero]
        have hnot : ¬ ∀ j : Fin (r + 1),
            (coeffToPoly c).eval (ι (Fin.castLE (hrk.trans hkd) j)) = a (Fin.castLE hrk j) :=
          fun h => hprev fun j => h j.castSucc
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hmain := hgen k le_rfl
  have hidx : (fun j : Fin k => (Fin.castLE (le_rfl.trans hkd) j, a (Fin.castLE le_rfl j))) =
      nwDerivIdx hkd a := rfl
  rw [hidx] at hmain
  rw [hmain]
  have hprod : ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ (i : ℕ)),
        (X (i, (coeffToPoly c).eval (ι i)) : MvPolynomial (Fin d × E) K) =
      monomial (nwTailExp k ι c) 1 := by
    rw [nwTailExp, ← prod_X_eq_monomial_finsetExp, Finset.prod_image]
    intro i _ j _ h
    exact (Prod.mk.inj h).1
  rw [hprod]
  rfl

/-- Distinct polynomials in the same fiber `nwFiber e ι hkd a` yield distinct tail exponents. -/
theorem nwTailExp_injective_on_fiber [Field E] [Fintype E] [DecidableEq E] {d k e : ℕ}
    (ι : Fin d ↪ E) (hke : k ≤ e) (hed : e ≤ d) (a : Fin k → E) :
    Set.InjOn (nwTailExp k ι) (nwFiber e ι (hke.trans hed) a : Set (Fin e → E)) := by
  intro c₁ hc₁ c₂ hc₂ hEq
  rw [Finset.mem_coe, mem_nwFiber_iff] at hc₁ hc₂
  by_contra hne
  have hagree : ∀ i : Fin d, (coeffToPoly c₁).eval (ι i) = (coeffToPoly c₂).eval (ι i) := by
    intro i
    by_cases hi : (i : ℕ) < k
    · exact (hc₁ ⟨i, hi⟩).trans (hc₂ ⟨i, hi⟩).symm
    · have hge : k ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hmem1 : (i, (coeffToPoly c₁).eval (ι i)) ∈ (nwTailExp k ι c₁).support :=
        (mem_nwTailExp_support_iff k ι c₁ _).mpr ⟨hge, rfl⟩
      rw [hEq] at hmem1
      exact ((mem_nwTailExp_support_iff k ι c₂ _).mp hmem1).2.symm
  have hlt := card_agree_lt_of_ne hne (Finset.univ.image ι)
  have hfilt : (Finset.univ.image ι).filter
      (fun u => (coeffToPoly c₁).eval u = (coeffToPoly c₂).eval u) = Finset.univ.image ι := by
    rw [Finset.filter_eq_self]
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hagree i
  rw [hfilt, Finset.card_image_of_injective _ ι.injective, Finset.card_univ,
    Fintype.card_fin] at hlt
  omega

/-- Exact support of `iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι e)`. -/
theorem support_iteratedPDeriv_nwPoly [Field K] [Field E] [Fintype E] [DecidableEq E] {d k e : ℕ}
    (ι : Fin d ↪ E) (hke : k ≤ e) (hed : e ≤ d) (a : Fin k → E) :
    (iteratedPDeriv (nwDerivIdx (hke.trans hed) a) (nwPoly K ι e)).support =
      (nwFiber e ι (hke.trans hed) a).image (nwTailExp k ι) := by
  classical
  have hsum : iteratedPDeriv (nwDerivIdx (hke.trans hed) a) (nwPoly K ι e) =
      ∑ c ∈ nwFiber e ι (hke.trans hed) a, (monomial (nwTailExp k ι c) (1 : K)) := by
    rw [nwPoly_eq_sum_of_le (K := K) ι hed, map_sum]
    simp_rw [iteratedPDeriv_nwMonomial]
    rw [← Finset.sum_filter]
    rfl
  rw [hsum]
  ext μ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.mem_image]
  simp only [MvPolynomial.coeff_monomial]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    apply hne
    refine Finset.sum_eq_zero fun c hc => ?_
    simp [hnot c hc]
  · rintro ⟨c, hc, rfl⟩
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' hc' hne
      have hneq : nwTailExp k ι c' ≠ nwTailExp k ι c := fun heq =>
        hne (nwTailExp_injective_on_fiber ι hke hed a hc' hc heq)
      simp [hneq]
    · intro h; exact absurd hc h

/-- Exact support cardinality `|supp(∂_a NW_{d,m,e})| = m^(e - k)`. -/
theorem card_support_iteratedPDeriv_nwPoly [Field K] [Field E] [Fintype E]
    {d k e : ℕ} (ι : Fin d ↪ E) (hke : k ≤ e) (hed : e ≤ d) (a : Fin k → E) :
    (iteratedPDeriv (nwDerivIdx (hke.trans hed) a) (nwPoly K ι e)).support.card =
      (Fintype.card E) ^ (e - k) := by
  classical
  rw [support_iteratedPDeriv_nwPoly ι hke hed a,
    Finset.card_image_of_injOn (nwTailExp_injective_on_fiber ι hke hed a),
    card_nwFiber_eq e ι hke hed a]

/-- Number of pairs `(c₁, c₂) ∈ nwFiber a × nwFiber a'` with `c₁ ≠ c₂` whose tail exponents agree
on exactly `t` tail coordinates is at most `m^(e-k) * choose (d-k) t * m^(e - (k + t))`. -/
theorem card_pairs_nwFiber_agree_le [Field E] [Fintype E] [DecidableEq E] {d k e : ℕ}
    (ι : Fin d ↪ E) (hke : k ≤ e) (hed : e ≤ d) (a a' : Fin k → E) (t : ℕ) :
    ((nwFiber e ι (hke.trans hed) a ×ˢ nwFiber e ι (hke.trans hed) a').filter fun p =>
        p.1 ≠ p.2 ∧ ((nwTailExp k ι p.1).support ∩ (nwTailExp k ι p.2).support).card = t).card ≤
      (Fintype.card E) ^ (e - k) * (d - k).choose t * (Fintype.card E) ^ (e - (k + t)) := by
  set tailRows : Finset (Fin d) := Finset.univ.filter fun i : Fin d => k ≤ (i : ℕ)
  set headRows : Finset (Fin d) := Finset.univ.filter fun i : Fin d => (i : ℕ) < k
  have hhead_card : headRows.card = k := by
    rw [← Fintype.card_fin k, ← Finset.card_univ]
    refine Finset.card_bij (fun (i : Fin d) (hi : i ∈ headRows) =>
      (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun j : Fin k => (j : ℕ)) h)
    · intro j _; exact ⟨Fin.castLE (hke.trans hed) j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  have htail_card : tailRows.card = d - k := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun i : Fin d => (i : ℕ) < k)
    have htail_eq : tailRows = Finset.univ.filter (fun i : Fin d => ¬ (i : ℕ) < k) := by
      ext i; simp [tailRows]
    rw [Finset.card_univ, Fintype.card_fin, ← htail_eq] at htot
    change headRows.card + tailRows.card = d at htot
    omega
  have hinter_eq : ∀ c₁ c₂ : Fin e → E,
      ((nwTailExp k ι c₁).support ∩ (nwTailExp k ι c₂).support).card =
        (tailRows.filter fun i =>
          (coeffToPoly c₁).eval (ι i) = (coeffToPoly c₂).eval (ι i)).card := by
    intro c₁ c₂
    symm
    refine Finset.card_bij (fun i _ => (i, (coeffToPoly c₁).eval (ι i))) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hge : k ≤ (i : ℕ) := (Finset.mem_filter.mp hi.1).2
      rw [Finset.mem_inter, mem_nwTailExp_support_iff, mem_nwTailExp_support_iff]
      exact ⟨⟨hge, rfl⟩, ⟨hge, hi.2.symm⟩⟩
    · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
    · intro v hv
      rw [Finset.mem_inter, mem_nwTailExp_support_iff, mem_nwTailExp_support_iff] at hv
      refine ⟨v.1, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1.1⟩, hv.1.2.trans hv.2.2.symm⟩,
        Prod.ext rfl hv.1.2⟩
  let validC2 (c₁ : Fin e → E) (T : Finset (Fin d)) : Finset (Fin e → E) :=
    Finset.univ.filter fun c₂ : Fin e → E =>
      ∀ i ∈ headRows ∪ T,
        (coeffToPoly c₂).eval (ι i) =
          if h : (i : ℕ) < k then a' ⟨i, h⟩ else (coeffToPoly c₁).eval (ι i)
  have hsub : ((nwFiber e ι (hke.trans hed) a ×ˢ nwFiber e ι (hke.trans hed) a').filter fun p =>
      p.1 ≠ p.2 ∧ ((nwTailExp k ι p.1).support ∩ (nwTailExp k ι p.2).support).card = t) ⊆
      (nwFiber e ι (hke.trans hed) a).biUnion fun c₁ =>
        (tailRows.powersetCard t).biUnion fun T =>
          (validC2 c₁ T).image fun c₂ => (c₁, c₂) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    set T := tailRows.filter fun i => (coeffToPoly p.1).eval (ι i) = (coeffToPoly p.2).eval (ι i)
    have hTmem : T ∈ tailRows.powersetCard t := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.filter_subset _ _, (hinter_eq p.1 p.2).symm.trans hp.2.2⟩
    refine Finset.mem_biUnion.mpr ⟨p.1, hp.1.1, Finset.mem_biUnion.mpr ⟨T, hTmem, ?_⟩⟩
    refine Finset.mem_image.mpr ⟨p.2, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hhead | hT
    · have hlt : (i : ℕ) < k := (Finset.mem_filter.mp hhead).2
      simp only [hlt, ↓reduceDIte]
      exact (mem_nwFiber_iff e ι (hke.trans hed) a' p.2).mp hp.1.2 ⟨i, hlt⟩
    · have hiT := Finset.mem_filter.mp hT
      have hge : k ≤ (i : ℕ) := (Finset.mem_filter.mp hiT.1).2
      have hnot : ¬ (i : ℕ) < k := by omega
      simp only [hnot, ↓reduceDIte]
      exact hiT.2.symm
  have hcard_c2 : ∀ c₁, ∀ T ∈ tailRows.powersetCard t,
      (validC2 c₁ T).card ≤ (Fintype.card E) ^ (e - (k + t)) := by
    intro c₁ T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hdisj : Disjoint headRows T := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp (hT'.1 hi2)).2
      omega
    have hunion : (headRows ∪ T).card = k + t := by
      rw [Finset.card_union_of_disjoint hdisj, hhead_card, hT'.2]
    simpa [validC2, hunion] using card_eval_eq_on_subset_le (e := e) ι (headRows ∪ T)
      (fun i => if h : (i : ℕ) < k then a' ⟨i, h⟩ else (coeffToPoly c₁).eval (ι i))
  calc ((nwFiber e ι (hke.trans hed) a ×ˢ nwFiber e ι (hke.trans hed) a').filter fun p =>
          p.1 ≠ p.2 ∧ ((nwTailExp k ι p.1).support ∩ (nwTailExp k ι p.2).support).card = t).card
      ≤ ((nwFiber e ι (hke.trans hed) a).biUnion fun c₁ =>
          (tailRows.powersetCard t).biUnion fun T =>
            (validC2 c₁ T).image fun c₂ => (c₁, c₂)).card := Finset.card_le_card hsub
    _ ≤ ∑ c₁ ∈ nwFiber e ι (hke.trans hed) a,
          ((tailRows.powersetCard t).biUnion fun T =>
            (validC2 c₁ T).image fun c₂ => (c₁, c₂)).card := Finset.card_biUnion_le
    _ ≤ ∑ c₁ ∈ nwFiber e ι (hke.trans hed) a,
          ∑ T ∈ tailRows.powersetCard t, ((validC2 c₁ T).image fun c₂ => (c₁, c₂)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ _c₁ ∈ nwFiber e ι (hke.trans hed) a,
          ∑ _T ∈ tailRows.powersetCard t, (Fintype.card E) ^ (e - (k + t)) :=
        Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun T hT =>
          Finset.card_image_le.trans (hcard_c2 c₁ T hT)
    _ = (nwFiber e ι (hke.trans hed) a).card * (tailRows.powersetCard t).card *
          (Fintype.card E) ^ (e - (k + t)) := by
        simp [Finset.sum_const, smul_eq_mul, mul_assoc]
    _ = (Fintype.card E) ^ (e - k) * (d - k).choose t * (Fintype.card E) ^ (e - (k + t)) := by
        rw [card_nwFiber_eq e ι hke hed a, Finset.card_powersetCard, htail_card]

/-- Any two distinct degree-`< e` polynomials have tail overlap strictly less than `e`. -/
theorem inter_nwTailExp_lt_of_ne [Field E] [DecidableEq E] {d k e : ℕ}
    (ι : Fin d ↪ E) {c₁ c₂ : Fin e → E} (hne : c₁ ≠ c₂) :
    ((nwTailExp k ι c₁).support ∩ (nwTailExp k ι c₂).support).card < e := by
  have hlt := card_agree_lt_of_ne hne (Finset.univ.image ι)
  have hcard : ((nwTailExp k ι c₁).support ∩ (nwTailExp k ι c₂).support).card ≤
      ((Finset.univ.image ι).filter fun u =>
        (coeffToPoly c₁).eval u = (coeffToPoly c₂).eval u).card := by
    refine Finset.card_le_card_of_injOn (fun v : Fin d × E => ι v.1) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_inter, mem_nwTailExp_support_iff,
        mem_nwTailExp_support_iff] at hv
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hv.1.2.trans hv.2.2.symm⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hi : v₁.1 = v₂.1 := ι.injective hEq
      rw [Finset.mem_coe, Finset.mem_inter, mem_nwTailExp_support_iff] at hv₁ hv₂
      exact Prod.ext hi (hv₁.1.2.symm.trans (by rw [hi]; exact hv₂.1.2))
  exact hcard.trans_lt hlt

/-- Any two distinct degree-`< e` polynomials in the same fiber `nwFiber e ι hkd a` have tail
overlap strictly less than `e - k`. -/
theorem inter_nwTailExp_lt_sub_of_same_fiber [Field E] [Fintype E] [DecidableEq E] {d k e : ℕ}
    (ι : Fin d ↪ E) (hke : k ≤ e) (hed : e ≤ d) (a : Fin k → E) {c₁ c₂ : Fin e → E}
    (hc₁ : c₁ ∈ nwFiber e ι (hke.trans hed) a) (hc₂ : c₂ ∈ nwFiber e ι (hke.trans hed) a)
    (hne : c₁ ≠ c₂) :
    ((nwTailExp k ι c₁).support ∩ (nwTailExp k ι c₂).support).card < e - k := by
  have hlt := card_agree_lt_of_ne hne (Finset.univ.image ι)
  set tailAgree : Finset (Fin d) :=
    (Finset.univ.filter fun i : Fin d => k ≤ (i : ℕ)).filter fun i =>
      (coeffToPoly c₁).eval (ι i) = (coeffToPoly c₂).eval (ι i)
  set headSet : Finset (Fin d) := Finset.univ.filter fun i : Fin d => (i : ℕ) < k
  have hdisj : Disjoint headSet tailAgree := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
    omega
  have hhead_card : headSet.card = k := by
    rw [← Fintype.card_fin k, ← Finset.card_univ]
    refine Finset.card_bij (fun (i : Fin d) (hi : i ∈ headSet) =>
      (⟨i, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg (fun j : Fin k => (j : ℕ)) h)
    · intro j _; exact ⟨Fin.castLE (hke.trans hed) j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  have hsub : (headSet ∪ tailAgree).image ι ⊆
      (Finset.univ.image ι).filter fun u => (coeffToPoly c₁).eval u = (coeffToPoly c₂).eval u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rcases Finset.mem_union.mp hi with h1 | h2
    · have hlti : (i : ℕ) < k := (Finset.mem_filter.mp h1).2
      rw [mem_nwFiber_iff] at hc₁ hc₂
      exact (hc₁ ⟨i, hlti⟩).trans (hc₂ ⟨i, hlti⟩).symm
    · exact (Finset.mem_filter.mp h2).2
  have hcard_le : k + tailAgree.card < e := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_union_of_disjoint hdisj,
      hhead_card] at h1
    exact h1.trans_lt hlt
  have hinter_le : ((nwTailExp k ι c₁).support ∩ (nwTailExp k ι c₂).support).card ≤
      tailAgree.card := by
    refine Finset.card_le_card_of_injOn (fun v : Fin d × E => v.1) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_inter, mem_nwTailExp_support_iff,
        mem_nwTailExp_support_iff] at hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hv.1.1⟩, hv.1.2.trans hv.2.2.symm⟩
    · intro v₁ hv₁ v₂ hv₂ hi
      dsimp only at hi
      rw [Finset.mem_coe, Finset.mem_inter, mem_nwTailExp_support_iff] at hv₁ hv₂
      exact Prod.ext hi (hv₁.1.2.symm.trans (by rw [hi]; exact hv₂.1.2))
  omega

end NWDerivatives

end Papers.arxiv_1507_00177
