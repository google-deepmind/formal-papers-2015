module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Nardulli, Francesco G. Russo, "Two
   bounds on the noncommuting graph", arXiv:1502.01287 (arXiv:1502.01287v1),
   https://arxiv.org/abs/1502.01287, DOI: https://doi.org/10.1515/math-2015-0027. Original paper
   copyright (c) 2015 Stefano Nardulli, Francesco G. Russo, licensed under Creative Commons
   Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_1502_01287.WeightedSobolev

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Nash

/-!
# Quantitative Sobolev–Nash Equivalence and Specialization to the Noncommuting Graph

This module formalizes Section 3 of Stefano Nardulli and Francesco G. Russo, *"Two bounds on the
noncommuting graph"*, `arXiv:1502.01287v1` (*Central European Journal of Mathematics* **13** (2015),
273–282), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantitative Sobolev–Nash equivalence under Property $P(\delta, \iota, R_0)$**: proves the
   forward Hölder interpolation $(\dag) \Rightarrow (\dag\dag)$ with $B = A > 0$
   (`nash_of_sobolev_of_hasPropertyP`), the converse dyadic-truncation + finite-exhaustion
   implication $(\dag\dag) \Rightarrow (\dag)$ with explicit constant
   $A = (2^p - 1)^{2/p} 2^{2(p - 1)} B > 0$ (`sobolev_of_nash_of_hasPropertyP`), their equivalence
   for arbitrary functions $f : V \to \mathbb{R}$ supported in an arbitrary finite-measure domain
   $\Omega \subseteq V$ ($\mu(\Omega) < \infty$) (`sobolev_iff_nash_of_hasPropertyP`), and direct
   small-volume validity of both $(\dag)$ and $(\dag\dag)$ below `subsetIsoThreshold`
   (`sobolev_and_nash_of_hasPropertyP`).
2. **Sharpness counterexamples**: exhibits $K_3$ with Property $P(1, 1, 1)$ and $n = 2$ where
   $n - 2 = 0$ (`hasPropertyP_completeGraph_fin3_dim_eq_two`), and refutes unrestricted
   quantification over all $f \in \mathbb{R}^V$ on $\Gamma_{Q_8}$
   (`not_sobolev_or_nash_all_functions_q8`).
3. **Specialization to $\Gamma_G$, $Q_8$, and $S_3$**: combines `hasPropertyP_noncommutingGraph`,
   `three_le_noncommutingRelIsoDimTwo` ($\nu_2 \ge 3 > 2$), and `sobolev_iff_nash_of_hasPropertyP`
   to establish the Sobolev–Nash equivalence (`noncommutingGraph_sobolev_iff_nash`) and direct
   Dirichlet bounds on proper subsets $\Omega \subsetneq G \setminus Z(G)$
   (`noncommutingGraph_sobolev_and_nash`), evaluated explicitly on `QuaternionGroup 2` ($Q_8$,
   $p = 4$) and `Equiv.Perm (Fin 3)` ($S_3$, $p = 6$).

## Main declarations

All declarations live in `namespace Papers.arxiv_1502_01287`:

- **Sobolev–Nash equivalence and small-volume validity under Property $P$**:
  `nash_of_sobolev_of_hasPropertyP`, `sobolev_of_nash_of_hasPropertyP`,
  `sobolev_iff_nash_of_hasPropertyP`, `sobolev_and_nash_of_hasPropertyP`,
  `hasPropertyP_completeGraph_fin3_dim_eq_two`, `not_sobolev_or_nash_all_functions_q8`.
- **Sobolev–Nash equivalence and Dirichlet bounds on $\Gamma_G$, $Q_8$, and $S_3$**:
  `noncommutingGraph_sobolev_iff_nash`, `noncommutingGraph_sobolev_and_nash`,
  `q8_sobolev_and_nash`, `s3_sobolev_and_nash`.

## Source correspondence

- `main.tex` (`arXiv:1502.01287v1`):
  - Section 3, Theorem 3.1 (`main.tex:184–277`): `nash_of_sobolev_of_hasPropertyP`,
    `sobolev_of_nash_of_hasPropertyP`, `sobolev_iff_nash_of_hasPropertyP`,
    `sobolev_and_nash_of_hasPropertyP`.
  - Section 3, Corollary 3.2 (lines 281–285): `noncommutingGraph_sobolev_iff_nash`,
    `noncommutingGraph_sobolev_and_nash`, `q8_sobolev_and_nash`, `s3_sobolev_and_nash`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for full discussion:

- **Theorem 3.1 (lines 184–188) and Corollary 3.2 (lines 281–282)**:
  1. Exponent $p = 2n/(n - 2)$ requires $n > 2$ (`hasPropertyP_completeGraph_fin3_dim_eq_two`
     exhibits $K_3$ with $n = 2$, while on $\Gamma_G$ the bound $\nu_2 \ge 3 > 2$ holds
     automatically for every finite non-commutative group $G$).
  2. Both $(\dag)$ and $(\dag\dag)$ require the Dirichlet support restriction
     $\mathrm{supp}(f) \subseteq \Omega$ (with $\mu(\Omega) < \infty$ in general, and
     $\Omega \subsetneq G \setminus Z(G)$ on finite graphs); quantifying over all
     $f \in \mathbb{R}^V$ fails at $f \equiv 1$ on $\Gamma_{Q_8}$
     (`not_sobolev_or_nash_all_functions_q8`).
-/

public section

namespace Papers.arxiv_1502_01287

open PaperLib

/-! ### Section 3: Sobolev–Nash Equivalence under Property $P$ -/

section PropertyPNashSobolev

variable {X : Type*}

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (h : ∑' a : α, ENNReal.ofReal (f a) ≠ ⊤) : Summable f := by
  have hle : ∀ s : Finset α, ∑ a ∈ s, f a ≤ (∑' a : α, ENNReal.ofReal (f a)).toReal := fun s ↦ by
    have h1 : ENNReal.ofReal (∑ a ∈ s, f a) ≤ ∑' a : α, ENNReal.ofReal (f a) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hf a)]
      exact sum_le_tsum s
    have h2 : ENNReal.ofReal (∑ a ∈ s, f a) ≤
        ENNReal.ofReal (∑' a : α, ENNReal.ofReal (f a)).toReal := by
      simpa [ENNReal.ofReal_toReal h] using h1
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h2
  exact summable_of_sum_le hf hle

private lemma tsum_ofReal_eq_ofReal_tsum {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hsum : Summable f) :
    (∑' a : α, ENNReal.ofReal (f a)) = ENNReal.ofReal (∑' a : α, f a) := by
  exact (ENNReal.ofReal_tsum_of_nonneg hf hsum).symm

private lemma tsum_ofReal_finsupp_deg {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {s : ℝ} (hs : 0 < s) (g : X →₀ ℝ) :
    (∑' x : X, ENNReal.ofReal (|g x| ^ s * WeightedGraph.weightedDegree b x)) =
      ENNReal.ofReal (∑ x ∈ g.support, |g x| ^ s * WeightedGraph.weightedDegree b x) := by
  classical
  have hzero : ∀ x ∉ g.support,
      ENNReal.ofReal (|g x| ^ s * WeightedGraph.weightedDegree b x) = 0 := fun x hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, abs_zero, Real.zero_rpow hs.ne', zero_mul,
      ENNReal.ofReal_zero]
  rw [tsum_eq_sum hzero,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s) (WeightedGraph.weightedDegree_nonneg hb x)]

private lemma tsum_ofReal_finsupp_energy {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    (g : X →₀ ℝ) :
    (∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (g q.2 - g q.1) ^ 2)) =
      ENNReal.ofReal (∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) :=
  tsum_ofReal_eq_ofReal_tsum (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _))
    (WeightedGraph.summable_weight_mul_sq_sub hb g)

private lemma clamp_abs_sub_le {M : ℝ} (hM : 0 ≤ M) (a b : ℝ) :
    |max (-M) (min M b) - max (-M) (min M a)| ≤ |b - a| := by
  have h1 : ∀ u v : ℝ, |min M u - min M v| ≤ |u - v| := fun u v ↦ by
    rcases le_total u M with hu | hu <;> rcases le_total v M with hv | hv
    · rw [min_eq_right hu, min_eq_right hv]
    · rw [min_eq_right hu, min_eq_left hv, abs_le]
      exact ⟨by linarith [neg_abs_le (u - v)], by linarith [abs_nonneg (u - v)]⟩
    · rw [min_eq_left hu, min_eq_right hv, abs_le]
      exact ⟨by linarith [abs_nonneg (u - v)], by linarith [le_abs_self (u - v)]⟩
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : ∀ u v : ℝ, |max (-M) u - max (-M) v| ≤ |u - v| := fun u v ↦ by
    rcases le_total (-M) u with hu | hu <;> rcases le_total (-M) v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_le]
      exact ⟨by linarith [abs_nonneg (u - v)], by linarith [le_abs_self (u - v)]⟩
    · rw [max_eq_left hu, max_eq_right hv, abs_le]
      exact ⟨by linarith [neg_abs_le (u - v)], by linarith [abs_nonneg (u - v)]⟩
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  have _ := hM
  exact (h2 (min M b) (min M a)).trans (h1 b a)

private lemma summable_prod_subtype_weight {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {Ω : Set X} (hΩ : Summable fun x : Ω ↦ WeightedGraph.weightedDegree b x.1) :
    Summable fun p : Ω × X ↦ b p.1.1 p.2 := by
  refine (summable_prod_of_nonneg fun p : Ω × X ↦ hb.nonneg p.1.1 p.2).mpr
    ⟨fun u ↦ hb.summable u.1, ?_⟩
  simpa only [WeightedGraph.weightedDegree_def] using hΩ

private lemma summable_tail_fst {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {Ω : Set X} [DecidablePred (· ∈ Ω)]
    (hΩ : Summable fun x : Ω ↦ WeightedGraph.weightedDegree b x.1)
    (F₀ : Finset Ω) [DecidablePred (· ∈ F₀)] :
    Summable (fun q : X × X ↦
      if h : q.1 ∈ Ω then if (⟨q.1, h⟩ : Ω) ∈ F₀ then 0 else b q.1 q.2 else 0) ∧
      (∑' q : X × X,
        if h : q.1 ∈ Ω then if (⟨q.1, h⟩ : Ω) ∈ F₀ then 0 else b q.1 q.2 else 0) =
        (∑' u : Ω, WeightedGraph.weightedDegree b u.1) -
          ∑ u ∈ F₀, WeightedGraph.weightedDegree b u.1 := by
  classical
  let φ : Ω × X → X × X := fun p ↦ (p.1.1, p.2)
  have hφ : Function.Injective φ := fun p₁ p₂ h ↦ by
    rcases p₁ with ⟨⟨x₁, hx₁⟩, y₁⟩; rcases p₂ with ⟨⟨x₂, hx₂⟩, y₂⟩
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  let g : Ω × X → ℝ := fun p ↦ if p.1 ∈ F₀ then 0 else b p.1.1 p.2
  have hg_sum : Summable g :=
    (summable_prod_subtype_weight hb hΩ).of_nonneg_of_le
      (fun p ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact hb.nonneg _ _])
      (fun p ↦ by dsimp only [g]; split_ifs <;> [exact hb.nonneg _ _; exact le_rfl])
  have hcomp : (fun q : X × X ↦
      if h : q.1 ∈ Ω then if (⟨q.1, h⟩ : Ω) ∈ F₀ then 0 else b q.1 q.2 else 0) =
      Function.extend φ g 0 := by
    ext q
    by_cases hq : q.1 ∈ Ω
    · have hex : φ (⟨q.1, hq⟩, q.2) = q := rfl
      rw [← hex, hφ.extend_apply]
      dsimp only [g, φ]
      split_ifs <;> rfl
    · have h0 : (if h : q.1 ∈ Ω then if (⟨q.1, h⟩ : Ω) ∈ F₀ then 0 else b q.1 q.2 else 0) = 0 := by
        simp [hq]
      rw [h0]
      exact (Function.extend_apply' (f := φ) g 0 q fun ⟨p, hp⟩ ↦ hq (hp ▸ p.1.2)).symm
  rw [hcomp]
  refine ⟨(summable_extend_zero hφ).mpr hg_sum, ?_⟩
  rw [tsum_extend_zero hφ]
  have hprod : ∑' p : Ω × X, g p =
      ∑' u : Ω, ∑' y : X, (if u ∈ F₀ then 0 else b u.1 y) := by
    rw [Summable.tsum_prod hg_sum]
  rw [hprod]
  have hrow : (fun u : Ω ↦ ∑' y : X, if u ∈ F₀ then 0 else b u.1 y) =
      fun u : Ω ↦ if u ∈ F₀ then 0 else WeightedGraph.weightedDegree b u.1 := by
    ext u
    by_cases hu : u ∈ F₀ <;> simp [hu, WeightedGraph.weightedDegree_def]
  rw [hrow]
  let wF₀ : Ω → ℝ := fun u ↦ if u ∈ F₀ then WeightedGraph.weightedDegree b u.1 else 0
  have hwF₀_sum : Summable wF₀ := hΩ.of_nonneg_of_le
    (fun u ↦ by
      dsimp only [wF₀]
      split_ifs <;> [exact WeightedGraph.weightedDegree_nonneg hb u.1; exact le_rfl])
    (fun u ↦ by
      dsimp only [wF₀]
      split_ifs <;> [exact le_rfl; exact WeightedGraph.weightedDegree_nonneg hb u.1])
  have hwF₀_eq : ∑' u : Ω, wF₀ u = ∑ u ∈ F₀, WeightedGraph.weightedDegree b u.1 := by
    have h1 : ∀ u ∉ F₀, wF₀ u = 0 := fun u hu ↦ by simp [wF₀, hu]
    have h2 : ∀ u ∈ F₀, wF₀ u = WeightedGraph.weightedDegree b u.1 := fun u hu ↦ by simp [wF₀, hu]
    rw [tsum_eq_sum h1]
    exact Finset.sum_congr rfl h2
  have hsub : (fun u : Ω ↦ if u ∈ F₀ then 0 else WeightedGraph.weightedDegree b u.1) =
      fun u : Ω ↦ WeightedGraph.weightedDegree b u.1 - wF₀ u := by
    ext u; dsimp only [wF₀]; by_cases hu : u ∈ F₀ <;> simp [hu]
  rw [hsub, Summable.tsum_sub hΩ hwF₀_sum, hwF₀_eq]

/-- **Theorem 3.1** (`main.tex:184–277`, label: `t2`, $(\dag) \Rightarrow (\dag\dag)$): on any
weighted graph $(X, b)$ satisfying Property $P(\delta, \iota, R_0)$ with effective dimension
$n := \delta \nu_{R_0 + 1} > 2$, exponent $p = \frac{2n}{n - 2}$, and any nonempty subset
$\Omega \subseteq X$ of finite measure $\mu(\Omega) < \infty$, if $(\dag)$ holds with constant
$A \in \mathbb{R}$ for all $g : X \to \mathbb{R}$ supported in $\Omega$, then $A > 0$ and
$(\dag\dag)$ holds on $\Omega$ with the same constant $B = A$. -/
theorem nash_of_sobolev_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {δ ι R₀ p A : ℝ} (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    {Ω : Set X} (hΩ : Ω.Nonempty)
    (hΩ_fin : Summable fun x : Ω ↦ WeightedGraph.weightedDegree b x.1)
    (hsob : ∀ g : X → ℝ, Function.support g ⊆ Ω →
      (∑' x : X, ENNReal.ofReal (|g x| ^ p * WeightedGraph.weightedDegree b x)) ^ (2 / p) ≤
        ENNReal.ofReal A * ∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (g q.2 - g q.1) ^ 2)) :
    0 < A ∧
      ∀ f : X → ℝ, Function.support f ⊆ Ω →
        (∑' x : X, ENNReal.ofReal (|f x| ^ 2 * WeightedGraph.weightedDegree b x)) ^
            (1 + 2 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) ≤
          ENNReal.ofReal A *
            (∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)) *
            (∑' x : X, ENNReal.ofReal (|f x| * WeightedGraph.weightedDegree b x)) ^
              (4 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) := by
  classical
  set n := δ * WeightedGraph.relIsoDim b hb (R₀ + 1)
  have hn_pos : 0 < n := by linarith
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hp_gt2 : 2 < p := by rw [hp, lt_div_iff₀ hn2_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have hp1_gt1 : 1 < p - 1 := by linarith
  have hnt : Nontrivial X := hP.nontrivial
  have hconn : (WeightedGraph.supportGraph b hb).Connected :=
    ((WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP).1
  have hdeg_all_pos : ∀ x : X, 0 < WeightedGraph.weightedDegree b x := fun x ↦ by
    simpa using @WeightedGraph.vertexMeasure_pos_of_nonempty X hnt b hb hconn {x}
      (Finset.singleton_nonempty x)
  obtain ⟨x₀, hx₀⟩ := hΩ
  let g₀ : X →₀ ℝ := Finsupp.single x₀ 1
  have hg₀_supp : g₀.support = {x₀} := by ext z; simp [g₀]
  have hg₀_sub : Function.support (g₀ : X → ℝ) ⊆ Ω := fun x hx ↦ by
    have hx' : x ∈ g₀.support := Finsupp.mem_support_iff.mpr hx
    rw [hg₀_supp, Finset.mem_singleton] at hx'
    rwa [hx']
  have htest := hsob g₀ hg₀_sub
  have hdeg_g₀ : (∑' x : X, ENNReal.ofReal (|g₀ x| ^ p * WeightedGraph.weightedDegree b x)) =
      ENNReal.ofReal (∑ x ∈ g₀.support, |g₀ x| ^ p * WeightedGraph.weightedDegree b x) :=
    tsum_ofReal_finsupp_deg hb hp_pos g₀
  have hE_g₀ : (∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (g₀ q.2 - g₀ q.1) ^ 2)) =
      ENNReal.ofReal (∑' q : X × X, b q.1 q.2 * (g₀ q.2 - g₀ q.1) ^ 2) :=
    tsum_ofReal_finsupp_energy hb g₀
  rw [hdeg_g₀, hE_g₀, hg₀_supp, Finset.sum_singleton, Finsupp.single_eq_same, abs_one,
    Real.one_rpow, one_mul] at htest
  have hlhs_pos : 0 < ENNReal.ofReal (WeightedGraph.weightedDegree b x₀) ^ (2 / p) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hdeg_all_pos x₀)) ENNReal.ofReal_ne_top
  have hA_pos : 0 < A := by
    by_contra hA_le
    push Not at hA_le
    rw [ENNReal.ofReal_of_nonpos hA_le, zero_mul] at htest
    exact (lt_of_lt_of_le hlhs_pos htest).false
  refine ⟨hA_pos, fun f hf ↦ ?_⟩
  set Lp_e := ∑' x : X, ENNReal.ofReal (|f x| ^ p * WeightedGraph.weightedDegree b x)
  set L2_e := ∑' x : X, ENNReal.ofReal (|f x| ^ 2 * WeightedGraph.weightedDegree b x)
  set L1_e := ∑' x : X, ENNReal.ofReal (|f x| * WeightedGraph.weightedDegree b x)
  set E_e := ∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)
  by_cases hE_top : E_e = ⊤
  · by_cases hL1_zero : L1_e = 0
    · have hf_zero : ∀ x : X, f x = 0 := fun x ↦ by
        have hterm0 : ENNReal.ofReal (|f x| * WeightedGraph.weightedDegree b x) = 0 :=
          le_antisymm
            ((le_tsum (fun y ↦ ENNReal.ofReal (|f y| * WeightedGraph.weightedDegree b y)) x).trans
              hL1_zero.le)
            zero_le
        rw [ENNReal.ofReal_eq_zero] at hterm0
        have hmul_zero : |f x| * WeightedGraph.weightedDegree b x = 0 :=
          le_antisymm hterm0 (mul_nonneg (abs_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x))
        rcases mul_eq_zero.mp hmul_zero with habs | hdeg0
        · exact abs_eq_zero.mp habs
        · exact absurd hdeg0 (hdeg_all_pos x).ne'
      have hL2_zero : L2_e = 0 := by
        simp [L2_e, hf_zero]
      rw [hL2_zero, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    · have hL1_rpow_ne0 : L1_e ^ (4 / n) ≠ 0 :=
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hL1_zero) (by positivity)).ne'
      have hAE_top : ENNReal.ofReal A * E_e = ⊤ := by
        rw [hE_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA_pos).ne']
      rw [hAE_top, ENNReal.top_mul]
      · exact le_top
      · exact hL1_rpow_ne0
  · have hsob_f := hsob f hf
    have hLp_top : Lp_e ≠ ⊤ := by
      have hpow_ne_top : Lp_e ^ (2 / p) ≠ ⊤ :=
        lt_top_iff_ne_top.mp (hsob_f.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.mpr hE_top)))
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hpow_ne_top
      exact hpow_ne_top rfl
    have hLp_sum : Summable fun x : X ↦ |f x| ^ p * WeightedGraph.weightedDegree b x :=
      summable_of_tsum_ofReal_ne_top
        (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (WeightedGraph.weightedDegree_nonneg hb x)) hLp_top
    have hE_sum : Summable fun q : X × X ↦ b q.1 q.2 * (f q.2 - f q.1) ^ 2 :=
      summable_of_tsum_ofReal_ne_top (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)) hE_top
    have hΩ_ind_sum : Summable (Ω.indicator (WeightedGraph.weightedDegree b)) :=
      summable_subtype_iff_indicator.mp hΩ_fin
    have hL1_sum : Summable fun x : X ↦ |f x| * WeightedGraph.weightedDegree b x := by
      refine (hΩ_ind_sum.add hLp_sum).of_nonneg_of_le
        (fun x ↦ mul_nonneg (abs_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x))
        fun x ↦ ?_
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
        have hdeg_nn := WeightedGraph.weightedDegree_nonneg hb x
        have habs : |f x| ≤ 1 + |f x| ^ p := by
          rcases le_or_gt |f x| 1 with hle | hgt
          · linarith [Real.rpow_nonneg (abs_nonneg (f x)) p]
          · have h1le : |f x| ^ (1 : ℝ) ≤ |f x| ^ p :=
              Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
            rw [Real.rpow_one] at h1le; linarith
        nlinarith
      · have hfx0 : f x = 0 := Function.notMem_support.mp fun hsup ↦ hx (hf hsup)
        simp [hfx0, hx, hp_pos.ne']
    have hL2_sum : Summable fun x : X ↦ |f x| ^ 2 * WeightedGraph.weightedDegree b x := by
      refine (hΩ_ind_sum.add hLp_sum).of_nonneg_of_le
        (fun x ↦ mul_nonneg (sq_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x))
        fun x ↦ ?_
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
        have hdeg_nn := WeightedGraph.weightedDegree_nonneg hb x
        have hsq : |f x| ^ 2 ≤ 1 + |f x| ^ p := by
          rcases le_or_gt |f x| 1 with hle | hgt
          · have : |f x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (f x)]
            linarith [Real.rpow_nonneg (abs_nonneg (f x)) p]
          · have h2le : |f x| ^ (2 : ℝ) ≤ |f x| ^ p :=
              Real.rpow_le_rpow_of_exponent_le hgt.le hp_gt2.le
            rw [Real.rpow_two] at h2le; linarith
        nlinarith
      · have hfx0 : f x = 0 := Function.notMem_support.mp fun hsup ↦ hx (hf hsup)
        simp [hfx0, hx, hp_pos.ne']
    set Lp := ∑' x : X, |f x| ^ p * WeightedGraph.weightedDegree b x
    set L2 := ∑' x : X, |f x| ^ 2 * WeightedGraph.weightedDegree b x
    set L1 := ∑' x : X, |f x| * WeightedGraph.weightedDegree b x
    set E := ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2
    have hLp_nn : 0 ≤ Lp := tsum_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (WeightedGraph.weightedDegree_nonneg hb x)
    have hL2_nn : 0 ≤ L2 := tsum_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x)
    have hL1_nn : 0 ≤ L1 := tsum_nonneg fun x ↦
      mul_nonneg (abs_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x)
    have hE_nn : 0 ≤ E := tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
    have hsob_r : Lp ^ (2 / p) ≤ A * E := by
      have h1 := hsob_f
      have hLp_e_eq : Lp_e = ENNReal.ofReal Lp := tsum_ofReal_eq_ofReal_tsum
        (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (WeightedGraph.weightedDegree_nonneg hb x)) hLp_sum
      have hE_e_eq : E_e = ENNReal.ofReal E := tsum_ofReal_eq_ofReal_tsum
        (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)) hE_sum
      change Lp_e ^ (2 / p) ≤ ENNReal.ofReal A * E_e at h1
      rw [hLp_e_eq, hE_e_eq, ENNReal.ofReal_rpow_of_nonneg hLp_nn (by positivity),
        ← ENNReal.ofReal_mul hA_pos.le] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA_pos.le hE_nn)).mp h1
    have hp1_pos : 0 < p - 1 := by linarith
    have hp2_pos : 0 < p - 2 := by linarith
    have hconj : (p - 1).HolderConjugate ((p - 1) / (p - 2)) :=
      Real.holderConjugate_iff.mpr ⟨hp1_gt1, by field_simp [hp1_pos.ne', hp2_pos.ne']; ring⟩
    have hu_eq : (fun x : X ↦ ((|f x| ^ p * WeightedGraph.weightedDegree b x) ^ (1 / (p - 1))) ^
        (p - 1)) = fun x : X ↦ |f x| ^ p * WeightedGraph.weightedDegree b x := by
      ext x; rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (WeightedGraph.weightedDegree_nonneg hb x)), one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    have hv_eq : (fun x : X ↦ ((|f x| * WeightedGraph.weightedDegree b x) ^ ((p - 2) / (p - 1))) ^
        ((p - 1) / (p - 2))) = fun x : X ↦ |f x| * WeightedGraph.weightedDegree b x := by
      ext x; rw [← Real.rpow_mul (mul_nonneg (abs_nonneg _)
        (WeightedGraph.weightedDegree_nonneg hb x)),
        show (p - 2) / (p - 1) * ((p - 1) / (p - 2)) = 1 by
          field_simp [hp1_pos.ne', hp2_pos.ne'],
        Real.rpow_one]
    have huv_eq : (fun x : X ↦ (|f x| ^ p * WeightedGraph.weightedDegree b x) ^ (1 / (p - 1)) *
        (|f x| * WeightedGraph.weightedDegree b x) ^ ((p - 2) / (p - 1))) =
        fun x : X ↦ |f x| ^ 2 * WeightedGraph.weightedDegree b x := by
      ext x
      have hdeg_nn := WeightedGraph.weightedDegree_nonneg hb x
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) p) hdeg_nn,
        Real.mul_rpow (abs_nonneg _) hdeg_nn, ← Real.rpow_mul (abs_nonneg _),
        mul_mul_mul_comm, ← Real.rpow_add' (abs_nonneg _) (by positivity :
          p * (1 / (p - 1)) + (p - 2) / (p - 1) ≠ 0),
        ← Real.rpow_add' hdeg_nn (by positivity : 1 / (p - 1) + (p - 2) / (p - 1) ≠ 0)]
      have hexp1 : p * (1 / (p - 1)) + (p - 2) / (p - 1) = 2 := by
        field_simp [hp1_pos.ne']; ring
      have hexp2 : 1 / (p - 1) + (p - 2) / (p - 1) = 1 := by
        field_simp [hp1_pos.ne']; ring
      rw [hexp1, hexp2, Real.rpow_two, Real.rpow_one]
    obtain ⟨_, hhold⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hconj
      (fun x ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (WeightedGraph.weightedDegree_nonneg hb x)) _)
      (fun x ↦ Real.rpow_nonneg (mul_nonneg (abs_nonneg _)
        (WeightedGraph.weightedDegree_nonneg hb x)) _)
      (hu_eq.symm ▸ hLp_sum) (hv_eq.symm ▸ hL1_sum)
    rw [hu_eq, hv_eq, huv_eq] at hhold
    have hLp_bound : Lp ^ (1 / (p - 1)) ≤ (A * E) ^ (p / (2 * (p - 1))) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hLp_nn (2 / p)) hsob_r
        (by positivity : 0 ≤ p / (2 * (p - 1)))
      rwa [← Real.rpow_mul hLp_nn,
        show 2 / p * (p / (2 * (p - 1))) = 1 / (p - 1) by field_simp [hp_pos.ne', hp1_pos.ne']] at h
    have hpow := Real.rpow_le_rpow hL2_nn
      (hhold.trans (mul_le_mul_of_nonneg_right hLp_bound (Real.rpow_nonneg hL1_nn _)))
      (by positivity : 0 ≤ 1 + 2 / n)
    have hp1_val : p - 1 = (n + 2) / (n - 2) := by rw [hp]; field_simp [hn2_pos.ne']; ring
    have hn_add2_ne : n + 2 ≠ 0 := by linarith
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hA_pos.le hE_nn) _) (Real.rpow_nonneg hL1_nn _),
      ← Real.rpow_mul (mul_nonneg hA_pos.le hE_nn), ← Real.rpow_mul hL1_nn,
      show p / (2 * (p - 1)) * (1 + 2 / n) = 1 by
        rw [hp1_val, hp]; field_simp [hn_pos.ne', hn2_pos.ne', hn_add2_ne],
      show 1 / ((p - 1) / (p - 2)) * (1 + 2 / n) = 4 / n by
        rw [hp1_val, hp]; field_simp [hn_pos.ne', hn2_pos.ne', hn_add2_ne]; ring,
      Real.rpow_one] at hpow
    have hpow_e := ENNReal.ofReal_le_ofReal hpow
    have hL2_e_eq : L2_e = ENNReal.ofReal L2 := tsum_ofReal_eq_ofReal_tsum
      (fun x ↦ mul_nonneg (sq_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x)) hL2_sum
    have hE_e_eq : E_e = ENNReal.ofReal E := tsum_ofReal_eq_ofReal_tsum
      (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)) hE_sum
    have hL1_e_eq : L1_e = ENNReal.ofReal L1 := tsum_ofReal_eq_ofReal_tsum
      (fun x ↦ mul_nonneg (abs_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x)) hL1_sum
    rw [← ENNReal.ofReal_rpow_of_nonneg hL2_nn (by positivity),
      ENNReal.ofReal_mul (mul_nonneg hA_pos.le hE_nn),
      ENNReal.ofReal_mul hA_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg hL1_nn (by positivity)] at hpow_e
    change L2_e ^ (1 + 2 / n) ≤ ENNReal.ofReal A * E_e * L1_e ^ (4 / n)
    rwa [hL2_e_eq, hE_e_eq, hL1_e_eq]

/-- **Theorem 3.1** (`main.tex:184–277`, label: `t2`, $(\dag\dag) \Rightarrow (\dag)$): on any
weighted graph $(X, b)$ satisfying Property $P(\delta, \iota, R_0)$ with effective dimension
$n := \delta \nu_{R_0 + 1} > 2$, exponent $p = \frac{2n}{n - 2}$, and any nonempty subset
$\Omega \subseteq X$ of finite measure $\mu(\Omega) < \infty$, if $(\dag\dag)$ holds with constant
$B \in \mathbb{R}$ for all $g : X \to \mathbb{R}$ supported in $\Omega$, then $B > 0$ and $(\dag)$
holds on $\Omega$ with explicit positive constant $A = (2^p - 1)^{2 / p} 2^{2(p - 1)} B$. -/
theorem sobolev_of_nash_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {δ ι R₀ p B : ℝ} (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    {Ω : Set X} (hΩ : Ω.Nonempty)
    (hΩ_fin : Summable fun x : Ω ↦ WeightedGraph.weightedDegree b x.1)
    (hnash : ∀ g : X → ℝ, Function.support g ⊆ Ω →
      (∑' x : X, ENNReal.ofReal (|g x| ^ 2 * WeightedGraph.weightedDegree b x)) ^
          (1 + 2 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) ≤
        ENNReal.ofReal B *
          (∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (g q.2 - g q.1) ^ 2)) *
          (∑' x : X, ENNReal.ofReal (|g x| * WeightedGraph.weightedDegree b x)) ^
            (4 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)))) :
    0 < ((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B ∧
      ∀ f : X → ℝ, Function.support f ⊆ Ω →
        (∑' x : X, ENNReal.ofReal (|f x| ^ p * WeightedGraph.weightedDegree b x)) ^ (2 / p) ≤
          ENNReal.ofReal (((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B) *
            ∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2) := by
  classical
  set n := δ * WeightedGraph.relIsoDim b hb (R₀ + 1)
  have hn_pos : 0 < n := by linarith
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hp_pos : 0 < p := zero_lt_two.trans (by rw [hp, lt_div_iff₀ hn2_pos]; linarith)
  have h2p_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp_pos)
  have hnt : Nontrivial X := hP.nontrivial
  have hconn : (WeightedGraph.supportGraph b hb).Connected :=
    ((WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP).1
  have hdeg_all_pos : ∀ x : X, 0 < WeightedGraph.weightedDegree b x := fun x ↦ by
    simpa using @WeightedGraph.vertexMeasure_pos_of_nonempty X hnt b hb hconn {x}
      (Finset.singleton_nonempty x)
  obtain ⟨x₀, hx₀⟩ := hΩ
  let g₀ : X →₀ ℝ := Finsupp.single x₀ 1
  have hg₀_supp : g₀.support = {x₀} := by ext z; simp [g₀]
  have hg₀_sub : Function.support (g₀ : X → ℝ) ⊆ Ω := fun x hx ↦ by
    have hx' : x ∈ g₀.support := Finsupp.mem_support_iff.mpr hx
    rw [hg₀_supp, Finset.mem_singleton] at hx'
    rwa [hx']
  have htest := hnash g₀ hg₀_sub
  have hdeg2_g₀ : (∑' x : X, ENNReal.ofReal (|g₀ x| ^ 2 * WeightedGraph.weightedDegree b x)) =
      ENNReal.ofReal (∑ x ∈ g₀.support, |g₀ x| ^ 2 * WeightedGraph.weightedDegree b x) := by
    simpa only [Real.rpow_two] using tsum_ofReal_finsupp_deg hb two_pos g₀
  have hdeg1_g₀ : (∑' x : X, ENNReal.ofReal (|g₀ x| * WeightedGraph.weightedDegree b x)) =
      ENNReal.ofReal (∑ x ∈ g₀.support, |g₀ x| * WeightedGraph.weightedDegree b x) := by
    simpa only [Real.rpow_one] using tsum_ofReal_finsupp_deg hb zero_lt_one g₀
  have hE_g₀ := tsum_ofReal_finsupp_energy hb g₀
  rw [hdeg2_g₀, hdeg1_g₀, hE_g₀, hg₀_supp, Finset.sum_singleton, Finset.sum_singleton,
    Finsupp.single_eq_same, abs_one, one_pow, one_mul] at htest
  have hlhs_pos : 0 < ENNReal.ofReal (WeightedGraph.weightedDegree b x₀) ^ (1 + 2 / n) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hdeg_all_pos x₀)) ENNReal.ofReal_ne_top
  have hB_pos : 0 < B := by
    by_contra hB_le
    push Not at hB_le
    rw [ENNReal.ofReal_of_nonpos hB_le, zero_mul, zero_mul] at htest
    exact (lt_of_lt_of_le hlhs_pos htest).false
  set A := ((2 : ℝ) ^ p - 1) ^ (2 / p) * (2 : ℝ) ^ (2 * (p - 1)) * B
  have hA_pos : 0 < A :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos h2p_pos _) (Real.rpow_pos_of_pos two_pos _)) hB_pos
  have hnash_finsupp : ∀ g : X →₀ ℝ, (g.support : Set X) ⊆ Ω →
      (∑ x ∈ g.support, |g x| ^ 2 * WeightedGraph.weightedDegree b x) ^ (1 + 2 / n) ≤
        B * (∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2) *
          (∑ x ∈ g.support, |g x| * WeightedGraph.weightedDegree b x) ^ (4 / n) := by
    intro g hg
    have hg_fun : Function.support (g : X → ℝ) ⊆ Ω := fun x hx ↦
      hg (Finsupp.mem_support_iff.mpr hx)
    have hg_e := hnash g hg_fun
    have hdeg2_g : (∑' x : X, ENNReal.ofReal (|g x| ^ 2 * WeightedGraph.weightedDegree b x)) =
        ENNReal.ofReal (∑ x ∈ g.support, |g x| ^ 2 * WeightedGraph.weightedDegree b x) := by
      simpa only [Real.rpow_two] using tsum_ofReal_finsupp_deg hb two_pos g
    have hdeg1_g : (∑' x : X, ENNReal.ofReal (|g x| * WeightedGraph.weightedDegree b x)) =
        ENNReal.ofReal (∑ x ∈ g.support, |g x| * WeightedGraph.weightedDegree b x) := by
      simpa only [Real.rpow_one] using tsum_ofReal_finsupp_deg hb zero_lt_one g
    have hE_g := tsum_ofReal_finsupp_energy hb g
    rw [hdeg2_g, hdeg1_g, hE_g] at hg_e
    have hL2_nn : 0 ≤ ∑ x ∈ g.support, |g x| ^ 2 * WeightedGraph.weightedDegree b x :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg (sq_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x)
    have hL1_nn : 0 ≤ ∑ x ∈ g.support, |g x| * WeightedGraph.weightedDegree b x :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg (abs_nonneg _) (WeightedGraph.weightedDegree_nonneg hb x)
    have hE_nn : 0 ≤ ∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2 :=
      tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
    rw [ENNReal.ofReal_rpow_of_nonneg hL2_nn (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hL1_nn (by positivity),
      ← ENNReal.ofReal_mul hB_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hB_pos.le hE_nn)] at hg_e
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hB_pos.le hE_nn) (Real.rpow_nonneg hL1_nn _))).mp hg_e
  have hsob_finsupp := WeightedGraph.sobolev_of_nash_finsupp hb Ω hn hp hB_pos.le hnash_finsupp
  refine ⟨hA_pos, fun f hf ↦ ?_⟩
  set E_e := ∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)
  by_cases hE_top : E_e = ⊤
  · rw [hE_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA_pos).ne']
    exact le_top
  · have hE_sum : Summable fun q : X × X ↦ b q.1 q.2 * (f q.2 - f q.1) ^ 2 :=
      summable_of_tsum_ofReal_ne_top (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)) hE_top
    set E := ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2
    have hE_nn : 0 ≤ E := tsum_nonneg fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
    have hfin_bound : ∀ F : Finset X,
        ∑ x ∈ F, |f x| ^ p * WeightedGraph.weightedDegree b x ≤ (A * E) ^ (p / 2) := by
      intro F
      let F_in : Finset X := F.filter (· ∈ Ω)
      have hF_sum_eq : ∑ x ∈ F, |f x| ^ p * WeightedGraph.weightedDegree b x =
          ∑ x ∈ F_in, |f x| ^ p * WeightedGraph.weightedDegree b x := by
        rw [← Finset.sum_filter_add_sum_filter_not F (· ∈ Ω)]
        have hzero : ∑ x ∈ F.filter (· ∉ Ω), |f x| ^ p * WeightedGraph.weightedDegree b x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxΩ : x ∉ Ω := (Finset.mem_filter.mp hx).2
          have hfx0 : f x = 0 := Function.notMem_support.mp fun hsup ↦ hxΩ (hf hsup)
          rw [hfx0, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
        rw [hzero, add_zero]
      rw [hF_sum_eq]
      let M : ℝ := 1 + ∑ x ∈ F_in, |f x|
      have hM_pos : 0 < M :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      let fM : X → ℝ := fun x ↦ max (-M) (min M (f x))
      have hfM_bound : ∀ x : X, |fM x| ≤ M := fun x ↦ by
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hfM_eq_on : ∀ x ∈ F_in, fM x = f x := fun x hx ↦ by
        have hle : |f x| ≤ M := by
          have h1 : |f x| ≤ ∑ y ∈ F_in, |f y| :=
            Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) hx
          linarith
        obtain ⟨hlo, hhi⟩ := abs_le.mp hle
        dsimp only [fM]
        rw [min_eq_right hhi, max_eq_right hlo]
      have hfM_supp : Function.support fM ⊆ Ω := fun x hx ↦ by
        by_contra hxΩ
        have hfx0 : f x = 0 := Function.notMem_support.mp fun hsup ↦ hxΩ (hf hsup)
        apply hx
        dsimp only [fM]
        rw [hfx0, min_eq_right hM_pos.le, max_eq_right (by linarith)]
      have hfM_energy : Summable (fun q : X × X ↦ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2) ∧
          (∑' q : X × X, b q.1 q.2 * (fM q.2 - fM q.1) ^ 2) ≤ E := by
        have hle_pt : ∀ q : X × X,
            b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 ≤ b q.1 q.2 * (f q.2 - f q.1) ^ 2 := fun q ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hb.nonneg q.1 q.2)
          rw [← sq_abs (fM q.2 - fM q.1), ← sq_abs (f q.2 - f q.1)]
          exact pow_le_pow_left₀ (abs_nonneg _) (clamp_abs_sub_le hM_pos.le (f q.1) (f q.2)) 2
        have hs : Summable fun q : X × X ↦ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 :=
          hE_sum.of_nonneg_of_le (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)) hle_pt
        exact ⟨hs, hs.tsum_le_tsum hle_pt hE_sum⟩
      have hFin_rpow_le : ∀ ε > 0,
          (∑ x ∈ F_in, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤ A * (E + ε) := by
        intro ε hε
        have htail_pos : 0 < ε / (8 * M ^ 2 + 1) := div_pos hε (by positivity)
        obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hΩ_fin.hasSum) (ε / (8 * M ^ 2 + 1)) htail_pos
        let F' : Finset X := F_in ∪ F₀.image Subtype.val
        have hF'_sub : (F' : Set X) ⊆ Ω := by
          intro x hx
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx1 | hx2
          · exact (Finset.mem_filter.mp hx1).2
          · rcases Finset.mem_image.mp hx2 with ⟨u, _, rfl⟩; exact u.2
        let g : X →₀ ℝ := Finsupp.onFinset F' (fun x ↦ if x ∈ F' then fM x else 0) fun x hx ↦ by
          by_contra hxF'; simp [hxF'] at hx
        have hg_supp : (g.support : Set X) ⊆ Ω := fun x hx ↦
          hF'_sub (Finsupp.support_onFinset_subset hx)
        have hsob_g := hsob_finsupp g hg_supp
        have hF_le_g : ∑ x ∈ F_in, |f x| ^ p * WeightedGraph.weightedDegree b x ≤
            ∑ x ∈ g.support, |g x| ^ p * WeightedGraph.weightedDegree b x := by
          have hsub1 : F_in.filter (fun x ↦ g x ≠ 0) ⊆ g.support := fun x hx ↦
            Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hx).2
          have heq_sum : ∑ x ∈ F_in, |f x| ^ p * WeightedGraph.weightedDegree b x =
              ∑ x ∈ F_in.filter (fun x ↦ g x ≠ 0),
                |g x| ^ p * WeightedGraph.weightedDegree b x := by
            rw [← Finset.sum_filter_add_sum_filter_not F_in (fun x ↦ g x ≠ 0)]
            have hzero2 : ∑ x ∈ F_in.filter (fun x ↦ ¬ g x ≠ 0),
                |f x| ^ p * WeightedGraph.weightedDegree b x = 0 := by
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              have hxF : x ∈ F_in := (Finset.mem_filter.mp hx).1
              have hgx0 : g x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
              have hxF' : x ∈ F' := Finset.mem_union_left _ hxF
              have hfx0 : f x = 0 := by
                rw [← hfM_eq_on x hxF]
                simpa [g, hxF'] using hgx0
              rw [hfx0, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
            rw [hzero2, add_zero]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxF : x ∈ F_in := (Finset.mem_filter.mp hx).1
            have hxF' : x ∈ F' := Finset.mem_union_left _ hxF
            have hgx : g x = f x := by
              simpa [g, hxF'] using hfM_eq_on x hxF
            rw [hgx]
          rw [heq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun x _ _ ↦
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
              (WeightedGraph.weightedDegree_nonneg hb x)
        have hF_rpow_le_g :
            (∑ x ∈ F_in, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
              (∑ x ∈ g.support, |g x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun x _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
              (WeightedGraph.weightedDegree_nonneg hb x))
            hF_le_g (by positivity)
        obtain ⟨hr1_sum, hr1_eq⟩ := summable_tail_fst hb hΩ_fin F₀
        let r1 : X × X → ℝ := fun q ↦
          if h : q.1 ∈ Ω then if (⟨q.1, h⟩ : Ω) ∈ F₀ then 0 else b q.1 q.2 else 0
        let r2 : X × X → ℝ := fun q ↦
          if h : q.2 ∈ Ω then if (⟨q.2, h⟩ : Ω) ∈ F₀ then 0 else b q.1 q.2 else 0
        have hr2_eq_comp : r2 = fun q : X × X ↦ r1 (Equiv.prodComm X X q) := by
          ext q; dsimp only [r1, r2, Equiv.prodComm]; simp [hb.symm q.1 q.2]
        have hr2_sum : Summable r2 := by
          rw [hr2_eq_comp]; exact (Equiv.prodComm X X).summable_iff.mpr hr1_sum
        have hr2_eq : ∑' q : X × X, r2 q = ∑' q : X × X, r1 q := by
          rw [hr2_eq_comp]; exact (Equiv.prodComm X X).tsum_eq r1
        have hpt_E : ∀ q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2 ≤
            b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 + 4 * M ^ 2 * (r1 q + r2 q) := by
          intro q
          have hr1_nn : 0 ≤ r1 q := by
            dsimp only [r1]; split_ifs <;> first | exact le_rfl | exact hb.nonneg _ _
          have hr2_nn : 0 ≤ r2 q := by
            dsimp only [r2]; split_ifs <;> first | exact le_rfl | exact hb.nonneg _ _
          have hgx_bound : ∀ x : X, |g x| ≤ M := fun x ↦ by
            dsimp only [g, Finsupp.onFinset_apply]; split_ifs
            · exact hfM_bound x
            · rw [abs_zero]; exact hM_pos.le
          have h_else : b q.1 q.2 * (g q.2 - g q.1) ^ 2 ≤ 4 * M ^ 2 * b q.1 q.2 := by
            have hdiff : (g q.2 - g q.1) ^ 2 ≤ 4 * M ^ 2 := by
              have h1 : |g q.2 - g q.1| ≤ 2 * M :=
                (abs_sub _ _).trans (by linarith [hgx_bound q.2, hgx_bound q.1])
              rw [← sq_abs (g q.2 - g q.1)]
              nlinarith [abs_nonneg (g q.2 - g q.1)]
            exact mul_le_mul_of_nonneg_left hdiff (hb.nonneg q.1 q.2) |>.trans_eq (by ring)
          by_cases h1 : q.1 ∈ F' <;> by_cases h2 : q.2 ∈ F'
          · have hg1 : g q.1 = fM q.1 := by simp [g, h1]
            have hg2 : g q.2 = fM q.2 := by simp [g, h2]
            rw [hg1, hg2]
            exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg hr1_nn hr2_nn))
          · by_cases h2Ω : q.2 ∈ Ω
            · have h2_not_F0 : (⟨q.2, h2Ω⟩ : Ω) ∉ F₀ := fun hmem ↦
                h2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨q.2, h2Ω⟩, hmem, rfl⟩))
              have hr2_val : r2 q = b q.1 q.2 := by simp [r2, h2Ω, h2_not_F0]
              have hr_le : b q.1 q.2 ≤ r1 q + r2 q := by linarith
              have hfm_nn : 0 ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 :=
                mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
              calc b q.1 q.2 * (g q.2 - g q.1) ^ 2
                  ≤ 4 * M ^ 2 * b q.1 q.2 := h_else
                _ ≤ 4 * M ^ 2 * (r1 q + r2 q) := mul_le_mul_of_nonneg_left hr_le (by positivity)
                _ ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 + 4 * M ^ 2 * (r1 q + r2 q) :=
                    le_add_of_nonneg_left hfm_nn
            · have hg1 : g q.1 = fM q.1 := by simp [g, h1]
              have hg2 : g q.2 = 0 := by simp [g, h2]
              have hfm2 : fM q.2 = 0 := Function.notMem_support.mp fun hs ↦ h2Ω (hfM_supp hs)
              rw [hg1, hg2, hfm2]
              exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg hr1_nn hr2_nn))
          · by_cases h1Ω : q.1 ∈ Ω
            · have h1_not_F0 : (⟨q.1, h1Ω⟩ : Ω) ∉ F₀ := fun hmem ↦
                h1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨q.1, h1Ω⟩, hmem, rfl⟩))
              have hr1_val : r1 q = b q.1 q.2 := by simp [r1, h1Ω, h1_not_F0]
              have hr_le : b q.1 q.2 ≤ r1 q + r2 q := by linarith
              have hfm_nn : 0 ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 :=
                mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
              calc b q.1 q.2 * (g q.2 - g q.1) ^ 2
                  ≤ 4 * M ^ 2 * b q.1 q.2 := h_else
                _ ≤ 4 * M ^ 2 * (r1 q + r2 q) := mul_le_mul_of_nonneg_left hr_le (by positivity)
                _ ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 + 4 * M ^ 2 * (r1 q + r2 q) :=
                    le_add_of_nonneg_left hfm_nn
            · have hg1 : g q.1 = 0 := by simp [g, h1]
              have hg2 : g q.2 = fM q.2 := by simp [g, h2]
              have hfm1 : fM q.1 = 0 := Function.notMem_support.mp fun hs ↦ h1Ω (hfM_supp hs)
              rw [hg1, hg2, hfm1]
              exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg hr1_nn hr2_nn))
          · by_cases h1Ω : q.1 ∈ Ω
            · have h1_not_F0 : (⟨q.1, h1Ω⟩ : Ω) ∉ F₀ := fun hmem ↦
                h1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨q.1, h1Ω⟩, hmem, rfl⟩))
              have hr1_val : r1 q = b q.1 q.2 := by simp [r1, h1Ω, h1_not_F0]
              have hr_le : b q.1 q.2 ≤ r1 q + r2 q := by linarith
              have hfm_nn : 0 ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 :=
                mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
              calc b q.1 q.2 * (g q.2 - g q.1) ^ 2
                  ≤ 4 * M ^ 2 * b q.1 q.2 := h_else
                _ ≤ 4 * M ^ 2 * (r1 q + r2 q) := mul_le_mul_of_nonneg_left hr_le (by positivity)
                _ ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 + 4 * M ^ 2 * (r1 q + r2 q) :=
                    le_add_of_nonneg_left hfm_nn
            · by_cases h2Ω : q.2 ∈ Ω
              · have h2_not_F0 : (⟨q.2, h2Ω⟩ : Ω) ∉ F₀ := fun hmem ↦
                  h2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨q.2, h2Ω⟩, hmem, rfl⟩))
                have hr2_val : r2 q = b q.1 q.2 := by simp [r2, h2Ω, h2_not_F0]
                have hr_le : b q.1 q.2 ≤ r1 q + r2 q := by linarith
                have hfm_nn : 0 ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 :=
                  mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)
                calc b q.1 q.2 * (g q.2 - g q.1) ^ 2
                    ≤ 4 * M ^ 2 * b q.1 q.2 := h_else
                  _ ≤ 4 * M ^ 2 * (r1 q + r2 q) := mul_le_mul_of_nonneg_left hr_le (by positivity)
                  _ ≤ b q.1 q.2 * (fM q.2 - fM q.1) ^ 2 + 4 * M ^ 2 * (r1 q + r2 q) :=
                      le_add_of_nonneg_left hfm_nn
              · have hg1 : g q.1 = 0 := by simp [g, h1]
                have hg2 : g q.2 = 0 := by simp [g, h2]
                have hfm1 : fM q.1 = 0 := Function.notMem_support.mp fun hs ↦ h1Ω (hfM_supp hs)
                have hfm2 : fM q.2 = 0 := Function.notMem_support.mp fun hs ↦ h2Ω (hfM_supp hs)
                rw [hg1, hg2, hfm1, hfm2]
                exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg hr1_nn hr2_nn))
        have hE_g_le : ∑' q : X × X, b q.1 q.2 * (g q.2 - g q.1) ^ 2 ≤ E + ε := by
          have hrhs_sum := hfM_energy.1.add ((hr1_sum.add hr2_sum).mul_left (4 * M ^ 2))
          have hle1 := (WeightedGraph.summable_weight_mul_sq_sub hb g).tsum_le_tsum hpt_E hrhs_sum
          rw [Summable.tsum_add hfM_energy.1 ((hr1_sum.add hr2_sum).mul_left (4 * M ^ 2)),
            tsum_mul_left, Summable.tsum_add hr1_sum hr2_sum, hr2_eq, hr1_eq] at hle1
          have hsum_le_tsum : ∑ u ∈ F₀, WeightedGraph.weightedDegree b u.1 ≤
              ∑' u : Ω, WeightedGraph.weightedDegree b u.1 :=
            hΩ_fin.sum_le_tsum F₀ fun u _ ↦ WeightedGraph.weightedDegree_nonneg hb u.1
          have htail_lt : (∑' u : Ω, WeightedGraph.weightedDegree b u.1) -
              ∑ u ∈ F₀, WeightedGraph.weightedDegree b u.1 < ε / (8 * M ^ 2 + 1) := by
            have hd := hF₀ F₀ le_rfl
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsum_le_tsum), neg_sub] at hd
            exact hd
          have htail_mul : 4 * M ^ 2 *
              (((∑' u : Ω, WeightedGraph.weightedDegree b u.1) -
                ∑ u ∈ F₀, WeightedGraph.weightedDegree b u.1) +
              ((∑' u : Ω, WeightedGraph.weightedDegree b u.1) -
                ∑ u ∈ F₀, WeightedGraph.weightedDegree b u.1)) ≤ ε := by
            have h1 : 8 * M ^ 2 * ((∑' u : Ω, WeightedGraph.weightedDegree b u.1) -
                ∑ u ∈ F₀, WeightedGraph.weightedDegree b u.1) ≤
                8 * M ^ 2 * (ε / (8 * M ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left htail_lt.le (by positivity)
            have h2 : 8 * M ^ 2 * (ε / (8 * M ^ 2 + 1)) ≤ ε := by
              calc 8 * M ^ 2 * (ε / (8 * M ^ 2 + 1))
                  = (8 * M ^ 2 / (8 * M ^ 2 + 1)) * ε := by ring
                _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
                      ((div_le_one (by positivity)).mpr (by linarith)) hε.le
                _ = ε := one_mul ε
            linarith
          linarith [hfM_energy.2]
        exact (hF_rpow_le_g.trans hsob_g).trans (mul_le_mul_of_nonneg_left hE_g_le hA_pos.le)
      have hFin_rpow_E :
          (∑ x ∈ F_in, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤ A * E := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1 := hFin_rpow_le (ε / A) (div_pos hε hA_pos)
        rwa [mul_add, mul_div_cancel₀ _ hA_pos.ne'] at h1
      have hpow_p2 := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (WeightedGraph.weightedDegree_nonneg hb x))
          (2 / p))
        hFin_rpow_E (by positivity : 0 ≤ p / 2)
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (WeightedGraph.weightedDegree_nonneg hb x)),
        show 2 / p * (p / 2) = 1 by field_simp [hp_pos.ne'], Real.rpow_one] at hpow_p2
    have hLp_sum : Summable fun x : X ↦ |f x| ^ p * WeightedGraph.weightedDegree b x :=
      summable_of_sum_le
        (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (WeightedGraph.weightedDegree_nonneg hb x)) hfin_bound
    have hLp_le : ∑' x : X, |f x| ^ p * WeightedGraph.weightedDegree b x ≤ (A * E) ^ (p / 2) :=
      hLp_sum.tsum_le_of_sum_le hfin_bound
    have hLp_rpow : (∑' x : X, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤ A * E := by
      have h := Real.rpow_le_rpow (tsum_nonneg fun x ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (WeightedGraph.weightedDegree_nonneg hb x))
        hLp_le (by positivity : 0 ≤ 2 / p)
      rwa [← Real.rpow_mul (mul_nonneg hA_pos.le hE_nn),
        show p / 2 * (2 / p) = 1 by field_simp [hp_pos.ne'], Real.rpow_one] at h
    have h_e := ENNReal.ofReal_le_ofReal hLp_rpow
    rw [← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (WeightedGraph.weightedDegree_nonneg hb x))
      (by positivity), ENNReal.ofReal_mul hA_pos.le,
      ← tsum_ofReal_eq_ofReal_tsum (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (WeightedGraph.weightedDegree_nonneg hb x)) hLp_sum] at h_e
    have hE_e_eq : E_e = ENNReal.ofReal E := tsum_ofReal_eq_ofReal_tsum
      (fun q ↦ mul_nonneg (hb.nonneg q.1 q.2) (sq_nonneg _)) hE_sum
    change (∑' x : X, ENNReal.ofReal (|f x| ^ p * WeightedGraph.weightedDegree b x)) ^ (2 / p) ≤
      ENNReal.ofReal A * E_e
    rwa [hE_e_eq]

/-- **Theorem 3.1** (`main.tex:184–277`, label: `t2`, equivalence of $(\dag)$ and $(\dag\dag)$):
on any weighted graph $(X, b)$ satisfying Property $P(\delta, \iota, R_0)$ with
$n := \delta \nu_{R_0 + 1} > 2$ and $p = \frac{2n}{n - 2}$, every finite-measure subset
$\Omega \subseteq X$ ($\mu(\Omega) < \infty$) has strictly positive vertex measure iff $\Omega$ is
nonempty, and the homogeneous $\ell^2$-Sobolev inequality $(\dag)$ on
$\{f : X \to \mathbb{R} \mid \mathrm{supp}(f) \subseteq \Omega\}$ is equivalent to the Nash
inequality $(\dag\dag)$ on $\{f : X \to \mathbb{R} \mid \mathrm{supp}(f) \subseteq \Omega\}$. -/
theorem sobolev_iff_nash_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {δ ι R₀ p : ℝ} (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    (Ω : Set X) (hΩ_fin : Summable fun x : Ω ↦ WeightedGraph.weightedDegree b x.1) :
    (Ω.Nonempty ↔ 0 < ∑' x : Ω, WeightedGraph.weightedDegree b x.1) ∧
      ((∃ A > 0, ∀ f : X → ℝ, Function.support f ⊆ Ω →
          (∑' x : X, ENNReal.ofReal (|f x| ^ p * WeightedGraph.weightedDegree b x)) ^ (2 / p) ≤
            ENNReal.ofReal A * ∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)) ↔
        (∃ B > 0, ∀ f : X → ℝ, Function.support f ⊆ Ω →
          (∑' x : X, ENNReal.ofReal (|f x| ^ 2 * WeightedGraph.weightedDegree b x)) ^
              (1 + 2 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))) ≤
            ENNReal.ofReal B *
              (∑' q : X × X, ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)) *
              (∑' x : X, ENNReal.ofReal (|f x| * WeightedGraph.weightedDegree b x)) ^
                (4 / (δ * WeightedGraph.relIsoDim b hb (R₀ + 1))))) := by
  have hnt : Nontrivial X := hP.nontrivial
  have hconn : (WeightedGraph.supportGraph b hb).Connected :=
    ((WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP).1
  refine ⟨⟨fun ⟨x₀, hx₀⟩ ↦ ?_, fun hpos ↦ ?_⟩, ?_⟩
  · have hdeg_pos : 0 < WeightedGraph.weightedDegree b x₀ := by
      simpa using @WeightedGraph.vertexMeasure_pos_of_nonempty X hnt b hb hconn {x₀}
        (Finset.singleton_nonempty x₀)
    exact hdeg_pos.trans_le (hΩ_fin.le_tsum ⟨x₀, hx₀⟩ fun u _ ↦
      WeightedGraph.weightedDegree_nonneg hb u.1)
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have : IsEmpty (∅ : Set X) := Set.isEmpty_coe_sort.mpr rfl
    rw [tsum_empty] at hpos
    exact lt_irrefl 0 hpos
  · constructor
    · rintro ⟨A, _, hA⟩
      rcases Set.eq_empty_or_nonempty Ω with rfl | hΩ_ne
      · refine ⟨1, one_pos, fun f hf ↦ ?_⟩
        have hf0 : f = 0 := funext fun x ↦ Function.notMem_support.mp fun hs ↦ hf hs
        have hL2_0 :
            (∑' x : X, ENNReal.ofReal (|f x| ^ 2 * WeightedGraph.weightedDegree b x)) = 0 := by
          simp [hf0]
        have hn_pos : 0 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1) := by linarith
        rw [hL2_0, ENNReal.zero_rpow_of_pos (by positivity)]
        exact zero_le
      · obtain ⟨hA_pos, hB⟩ := nash_of_sobolev_of_hasPropertyP hb hP hn hp hΩ_ne hΩ_fin hA
        exact ⟨A, hA_pos, hB⟩
    · rintro ⟨B, _, hB⟩
      rcases Set.eq_empty_or_nonempty Ω with rfl | hΩ_ne
      · refine ⟨1, one_pos, fun f hf ↦ ?_⟩
        have hf0 : f = 0 := funext fun x ↦ Function.notMem_support.mp fun hs ↦ hf hs
        have hn2_pos : 0 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2 := sub_pos.mpr hn
        have hp_pos : 0 < p := zero_lt_two.trans (by rw [hp, lt_div_iff₀ hn2_pos]; linarith)
        have hLp_0 :
            (∑' x : X, ENNReal.ofReal (|f x| ^ p * WeightedGraph.weightedDegree b x)) = 0 := by
          simp [hf0, Real.zero_rpow hp_pos.ne']
        rw [hLp_0, ENNReal.zero_rpow_of_pos (div_pos two_pos hp_pos)]
        exact zero_le
      · obtain ⟨hA_pos, hA⟩ := sobolev_of_nash_of_hasPropertyP hb hP hn hp hΩ_ne hΩ_fin hB
        exact ⟨_, hA_pos, hA⟩

/-- **Small-volume validity of both Sobolev $(\dag)$ and Nash $(\dag\dag)$ under Property
$P(\delta, \iota, R_0)$**: on a locally finite weighted graph $(X, b)$ satisfying Property
$P(\delta, \iota, R_0)$ with $n := \delta \nu_{R_0 + 1} > 2$, $p = \frac{2n}{n - 2}$, and uniform
vertex degree lower bound $\deg_b(x) \ge \omega > 0$, both $(\dag)$ and $(\dag\dag)$ hold directly
with explicit positive constants on every finite subset $\Omega \subseteq X$ satisfying
$\mu(\Omega) \le \mathrm{subsetIsoThreshold}(b, \delta, \iota, R_0, \omega)$. -/
theorem sobolev_and_nash_of_hasPropertyP {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    (hfin : WeightedGraph.IsLocallyFiniteWeight b) {δ ι R₀ ω p : ℝ}
    (hP : WeightedGraph.HasPropertyP b hb δ ι R₀)
    (hn : 2 < δ * WeightedGraph.relIsoDim b hb (R₀ + 1))
    (hp : p = 2 * (δ * WeightedGraph.relIsoDim b hb (R₀ + 1)) /
      (δ * WeightedGraph.relIsoDim b hb (R₀ + 1) - 2))
    (hω_pos : 0 < ω) (hω : ∀ x : X, ω ≤ WeightedGraph.weightedDegree b x)
    {Ω : Finset X}
    (hΩ : WeightedGraph.vertexMeasure b Ω ≤ WeightedGraph.subsetIsoThreshold b hb δ ι R₀ ω) :
    let ν := WeightedGraph.relIsoDim b hb (R₀ + 1)
    let n := δ * ν
    let c := ω ^ (1 / n) / ((4 : ℝ) ^ (n + 3) * ν * ι * Real.exp (2 * n))
    let C_SN := (2 * (n - 1) / (c * (n - 2))) ^ 2
    0 < C_SN ∧
      (∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
        (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
          C_SN * ∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) ∧
      (∀ f : X →₀ ℝ, (f.support : Set X) ⊆ (Ω : Set X) →
        (∑ x ∈ f.support, |f x| ^ 2 * WeightedGraph.weightedDegree b x) ^ (1 + 2 / n) ≤
          C_SN * (∑' q : X × X, b q.1 q.2 * (f q.2 - f q.1) ^ 2) *
            (∑ x ∈ f.support, |f x| * WeightedGraph.weightedDegree b x) ^ (4 / n)) := by
  let ν := WeightedGraph.relIsoDim b hb (R₀ + 1)
  let n := δ * ν
  let c := ω ^ (1 / n) / ((4 : ℝ) ^ (n + 3) * ν * ι * Real.exp (2 * n))
  let v₀ := WeightedGraph.subsetIsoThreshold b hb δ ι R₀ ω
  have hnt : Nontrivial X := hP.nontrivial
  rcases (WeightedGraph.hasPropertyP_iff b hb δ ι R₀).mp hP with ⟨hconn, hι, -, hR₀, -, -, -⟩
  have hν_ge1 : 1 ≤ ν := @WeightedGraph.one_le_relIsoDim X hnt b hb hconn (R₀ + 1) (by linarith)
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν_ge1
  have hn_pos : 0 < n := by linarith
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos hω_pos _) (by positivity)
  have hv₀_pos : 0 < v₀ :=
    hω_pos.trans (WeightedGraph.lt_subsetIsoThreshold_of_pos b hb δ ι R₀ hω_pos)
  have hiso : ∀ S : Finset X, WeightedGraph.vertexMeasure b S ≤ v₀ →
      c * (WeightedGraph.vertexMeasure b S) ^ (1 - 1 / n) ≤
        WeightedGraph.edgeBoundaryMeasure b S :=
    fun S hS ↦ WeightedGraph.subset_isoperimetric_of_hasPropertyP_of_one_lt hb hfin hP
      (by linarith) hω_pos hω S hS
  have hn1_pos : 0 < n - 1 := by linarith
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hCSN_pos : 0 < (2 * (n - 1) / (c * (n - 2))) ^ 2 := by positivity
  refine ⟨hCSN_pos, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have hsupp : WeightedGraph.vertexMeasure b f.support ≤ v₀ :=
      (WeightedGraph.vertexMeasure_mono hb (Finset.coe_subset.mp hf)).trans hΩ
    rw [hp]
    exact WeightedGraph.dirichlet_l2_sobolev_of_isoperimetry hb hc_pos hv₀_pos hn hiso hsupp
  · have hsupp : WeightedGraph.vertexMeasure b f.support ≤ v₀ :=
      (WeightedGraph.vertexMeasure_mono hb (Finset.coe_subset.mp hf)).trans hΩ
    exact WeightedGraph.nash_of_isoperimetry hb hc_pos hv₀_pos hn hiso hsupp

end PropertyPNashSobolev

/-! ### Sharpness Counterexamples for Section 3 -/

section Section3Counterexamples

/-- **Sharpness of $n > 2$ in Sobolev–Nash equivalence on $K_3$**: the complete graph $K_3$
(`⊤ : SimpleGraph (Fin 3)`) satisfies Property $P(1, 1, 1)$ with effective dimension
$n = 1 \cdot \nu_2 = 2$, so the denominator $n - 2$ in $p = \frac{2n}{n - 2}$ vanishes unless
$2 < n$ is assumed. -/
theorem hasPropertyP_completeGraph_fin3_dim_eq_two :
    let G : SimpleGraph (Fin 3) := ⊤
    let b := WeightedGraph.simpleGraphWeight G
    let hb := WeightedGraph.isGraphWeight_simpleGraphWeight G
    WeightedGraph.HasPropertyP b hb 1 1 1 ∧
      1 * WeightedGraph.relIsoDim b hb (1 + 1) = 2 ∧
      1 * WeightedGraph.relIsoDim b hb (1 + 1) - 2 = 0 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let b := WeightedGraph.simpleGraphWeight G
  let hb := WeightedGraph.isGraphWeight_simpleGraphWeight G
  have hdeg : ∀ x : Fin 3, G.degree x = 2 := fun x ↦ by fin_cases x <;> decide
  have hν : WeightedGraph.relIsoDim b hb (1 + 1) = 2 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num,
      WeightedGraph.relIsoDim_two_simpleGraphWeight G SimpleGraph.connected_top]
    have hset : {q : ℝ | ∃ x : Fin 3, q = (G.degree x : ℝ)} = {2} := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by simp [hx, hdeg x], fun hq ↦ ⟨0, by simp [hq, hdeg 0]⟩⟩
    rw [hset, csInf_singleton]
  exact ⟨WeightedGraph.hasPropertyP_completeGraph_fin3, by rw [hν]; norm_num, by rw [hν]; norm_num⟩

/-- **Counterexample to unrestricted quantification over all $f \in \mathbb{R}^V$ in $(\dag)$ and
$(\dag\dag)$ on $\Gamma_{Q_8}$**: the noncommuting graph of `QuaternionGroup 2` satisfies Property
$P(1, 1, 1)$ with $n = 4 > 2$ and $p = \frac{2n}{n - 2} = 4$, yet neither $(\dag)$ nor $(\dag\dag)$
holds for any real constant $A$ or $B$ when quantified over all functions
$f : \mathrm{Noncentral}(Q_8) \to \mathbb{R}$ without the Dirichlet support condition
$\mathrm{supp}(f) \subseteq \Omega$. -/
theorem not_sobolev_or_nash_all_functions_q8 :
    let b := noncommutingWeight (QuaternionGroup 2)
    let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
    let n := 1 * WeightedGraph.relIsoDim b hb (1 + 1)
    let p := 2 * n / (n - 2)
    WeightedGraph.HasPropertyP b hb 1 1 1 ∧
      n = 4 ∧
      p = 4 ∧
      (¬ ∃ A : ℝ, ∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ,
        (∑ x : Group.Noncentral (QuaternionGroup 2),
            |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (2 / p) ≤
          A * ∑ x : Group.Noncentral (QuaternionGroup 2),
            ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) ∧
      (¬ ∃ B : ℝ, ∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ,
        (∑ x : Group.Noncentral (QuaternionGroup 2),
            |f x| ^ 2 * WeightedGraph.weightedDegree b x) ^ (1 + 2 / n) ≤
          B * (∑ x : Group.Noncentral (QuaternionGroup 2),
              ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) *
            (∑ x : Group.Noncentral (QuaternionGroup 2),
              |f x| * WeightedGraph.weightedDegree b x) ^ (4 / n)) := by
  let b := noncommutingWeight (QuaternionGroup 2)
  let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
  have hdeg4 : ∀ x : Group.Noncentral (QuaternionGroup 2),
      ((Group.noncommutingGraph (QuaternionGroup 2)).degree x : ℝ) = 4 := fun x ↦ by
    rw [QuaternionGroup.isRegularOfDegree_noncommutingGraph_two x]; norm_num
  have hn_eq : 1 * WeightedGraph.relIsoDim b hb (1 + 1) = 4 := by
    rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, ← noncommutingRelIsoDimTwo_def,
      noncommutingRelIsoDimTwo_quaternionGroup_two]
  have hp_eq : 2 * (1 * WeightedGraph.relIsoDim b hb (1 + 1)) /
      (1 * WeightedGraph.relIsoDim b hb (1 + 1) - 2) = 4 := by
    rw [hn_eq]; norm_num
  refine ⟨hasPropertyP_noncommutingGraph (Group.nonempty_noncentral_iff.mp ⟨q8I⟩),
    hn_eq, hp_eq, ?_, ?_⟩
  · rintro ⟨A, hA⟩
    have hspec := hA (fun _ ↦ 1)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, abs_one, Real.one_rpow, one_mul, weightedDegree_noncommutingWeight,
      hdeg4, Finset.sum_const, Finset.card_univ, QuaternionGroup.fintypeCard_noncentral_two,
      nsmul_eq_mul] at hspec
    exact not_lt_of_ge hspec (Real.rpow_pos_of_pos (by norm_num) _)
  · rintro ⟨B, hB⟩
    have hspec := hB (fun _ ↦ 1)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, zero_mul, abs_one, one_pow, one_mul, weightedDegree_noncommutingWeight,
      hdeg4, Finset.sum_const, Finset.card_univ, QuaternionGroup.fintypeCard_noncentral_two,
      nsmul_eq_mul] at hspec
    exact not_lt_of_ge hspec (Real.rpow_pos_of_pos (by norm_num) _)

end Section3Counterexamples

/-! ### Section 3: Sobolev and Nash Inequalities on $\Gamma_G$, $Q_8$, and $S_3$ -/

section NoncommutingGraphNash

private lemma fintype_finsupp_deg_norm_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (f : Group.Noncentral G → ℝ) {s : ℝ} (hs : 0 < s) :
    ∑ x ∈ (Finsupp.equivFunOnFinite.symm f).support,
        |(Finsupp.equivFunOnFinite.symm f) x| ^ s *
          WeightedGraph.weightedDegree (noncommutingWeight G) x =
      ∑ x : Group.Noncentral G, |f x| ^ s * ((Group.noncommutingGraph G).degree x : ℝ) := by
  let f₀ : Group.Noncentral G →₀ ℝ := Finsupp.equivFunOnFinite.symm f
  have hf₀_apply : ∀ x : Group.Noncentral G, f₀ x = f x := fun _ ↦ rfl
  change ∑ x ∈ f₀.support,
      |f₀ x| ^ s * WeightedGraph.weightedDegree (noncommutingWeight G) x =
    ∑ x : Group.Noncentral G, |f x| ^ s * ((Group.noncommutingGraph G).degree x : ℝ)
  rw [Finset.sum_subset (Finset.subset_univ f₀.support) fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, abs_zero, Real.zero_rpow hs.ne', zero_mul]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hf₀_apply, weightedDegree_noncommutingWeight]

private lemma fintype_finsupp_energy_eq {V : Type*} [Fintype V]
    (b : V → V → ℝ) (f : V → ℝ) :
    (∑' q : V × V,
        b q.1 q.2 * ((Finsupp.equivFunOnFinite.symm f) q.2 -
          (Finsupp.equivFunOnFinite.symm f) q.1) ^ 2) =
      ∑ x : V, ∑ y : V, b x y * (f y - f x) ^ 2 := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  rfl

private lemma support_subset_iff_forall_notMem_eq_zero {V : Type*} [Finite V]
    (Ω : Finset V) (f : V → ℝ) :
    (((Finsupp.equivFunOnFinite.symm f).support : Set V) ⊆ (Ω : Set V)) ↔
      ∀ x ∉ Ω, f x = 0 := by
  let f₀ : V →₀ ℝ := Finsupp.equivFunOnFinite.symm f
  have hf₀_apply : ∀ x : V, f₀ x = f x := fun _ ↦ rfl
  change (f₀.support : Set V) ⊆ (Ω : Set V) ↔ ∀ x ∉ Ω, f x = 0
  constructor
  · intro hsub x hxΩ
    by_contra hne
    exact hxΩ (hsub (Finsupp.mem_support_iff.mpr (by rw [hf₀_apply]; exact hne)))
  · intro hvan x hx
    rw [Finset.mem_coe] at hx ⊢
    by_contra hxΩ
    exact (Finsupp.mem_support_iff.mp hx) (by rw [hf₀_apply]; exact hvan x hxΩ)

/-- **Corollary 3.2** (`main.tex:281–285`, quantitative Sobolev–Nash equivalence on $\Gamma_G$): for
every finite non-commutative group $G$ (where $\nu_2 \ge 3 > 2$ holds automatically) and every
subset $\Omega \subseteq G \setminus Z(G)$, setting $p = \frac{2\nu_2}{\nu_2 - 2}$, the homogeneous
$\ell^2$-Sobolev inequality $(\dag)$ and the Nash inequality $(\dag\dag)$ are equivalent on all
functions $f : \mathrm{Noncentral}\,G \to \mathbb{R}$ vanishing outside $\Omega$. -/
theorem noncommutingGraph_sobolev_iff_nash {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) (Ω : Finset (Group.Noncentral G)) :
    let b := noncommutingWeight G
    let ν₂ := noncommutingRelIsoDimTwo G
    let p := 2 * ν₂ / (ν₂ - 2)
    (∃ A > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
      (∑ x : Group.Noncentral G, |f x| ^ p * ((Group.noncommutingGraph G).degree x : ℝ)) ^
          (2 / p) ≤
        A * ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) ↔
    (∃ B > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
      (∑ x : Group.Noncentral G, |f x| ^ 2 * ((Group.noncommutingGraph G).degree x : ℝ)) ^
          (1 + 2 / ν₂) ≤
        B * (∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) *
          (∑ x : Group.Noncentral G, |f x| * ((Group.noncommutingGraph G).degree x : ℝ)) ^
            (4 / ν₂)) := by
  dsimp only
  let Γ := Group.noncommutingGraph G
  let b := noncommutingWeight G
  let hb := isGraphWeight_noncommutingWeight G
  let ν₂ := noncommutingRelIsoDimTwo G
  let p := 2 * ν₂ / (ν₂ - 2)
  have hν_eq_rel : 1 * WeightedGraph.relIsoDim b hb (1 + 1) = ν₂ := by
    rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, ← noncommutingRelIsoDimTwo_def]
  have hν_gt2 : 2 < ν₂ := by linarith [three_le_noncommutingRelIsoDimTwo hG]
  have hn_gt2 : 2 < 1 * WeightedGraph.relIsoDim b hb (1 + 1) := by linarith
  have hp_pos : 0 < p := div_pos (by linarith) (sub_pos.mpr hν_gt2)
  have hν_pos : 0 < ν₂ := by linarith
  have hp_rel : p = 2 * (1 * WeightedGraph.relIsoDim b hb (1 + 1)) /
      (1 * WeightedGraph.relIsoDim b hb (1 + 1) - 2) := by
    rw [hν_eq_rel]
  have hΩ_fin : Summable fun x : (Ω : Set (Group.Noncentral G)) ↦
      WeightedGraph.weightedDegree b x.1 := Summable.of_finite
  have heq := (sobolev_iff_nash_of_hasPropertyP hb (hasPropertyP_noncommutingGraph hG)
    hn_gt2 hp_rel (Ω : Set (Group.Noncentral G)) hΩ_fin).2
  rw [hν_eq_rel] at heq
  have hdeg_eq : ∀ (f : Group.Noncentral G → ℝ) {s : ℝ} (hs : 0 < s),
      (∑' x : Group.Noncentral G, ENNReal.ofReal (|f x| ^ s * WeightedGraph.weightedDegree b x)) =
        ENNReal.ofReal (∑ x : Group.Noncentral G, |f x| ^ s * (Γ.degree x : ℝ)) := fun f s _ ↦ by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s) (WeightedGraph.weightedDegree_nonneg hb x)]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [weightedDegree_noncommutingWeight]
  have hE_eq : ∀ f : Group.Noncentral G → ℝ,
      (∑' q : Group.Noncentral G × Group.Noncentral G,
          ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)) =
        ENNReal.ofReal
          (∑ x : Group.Noncentral G,
            ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) := fun f ↦ by
    rw [tsum_fintype, Fintype.sum_prod_type]
    dsimp only
    calc ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G,
            ENNReal.ofReal (b x y * (f y - f x) ^ 2)
        = ∑ x : Group.Noncentral G,
            ENNReal.ofReal (∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) :=
          Finset.sum_congr rfl fun x _ ↦ (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
            mul_nonneg (hb.nonneg x y) (sq_nonneg _)).symm
      _ = ENNReal.ofReal (∑ x : Group.Noncentral G,
            ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) :=
          (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
            mul_nonneg (hb.nonneg x y) (sq_nonneg _)).symm
  have hsupp_iff : ∀ f : Group.Noncentral G → ℝ,
      (Function.support f ⊆ (Ω : Set (Group.Noncentral G))) ↔ ∀ x ∉ Ω, f x = 0 := fun f ↦
    ⟨fun h x hx ↦ Function.notMem_support.mp fun hs ↦ hx (h hs),
     fun h x hx ↦ by by_contra hxΩ; exact (Function.mem_support.mp hx) (h x hxΩ)⟩
  have hsob_iff :
      (∃ A > 0, ∀ f : Group.Noncentral G → ℝ, Function.support f ⊆ (Ω : Set (Group.Noncentral G)) →
        (∑' x : Group.Noncentral G, ENNReal.ofReal (|f x| ^ p * WeightedGraph.weightedDegree b x)) ^
            (2 / p) ≤
          ENNReal.ofReal A *
            ∑' q : Group.Noncentral G × Group.Noncentral G,
              ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)) ↔
      (∃ A > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ p * (Γ.degree x : ℝ)) ^ (2 / p) ≤
          A * ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) := by
    refine exists_congr fun A ↦ and_congr_right fun hA ↦
      ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
    · have h0 := h f ((hsupp_iff f).mpr hf)
      have hL_nn : 0 ≤ ∑ x : Group.Noncentral G, |f x| ^ p * (Γ.degree x : ℝ) :=
        Finset.sum_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Nat.cast_nonneg _)
      have hE_nn :
          0 ≤ ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2 :=
        Finset.sum_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)
      rw [hdeg_eq f hp_pos, hE_eq f, ENNReal.ofReal_rpow_of_nonneg hL_nn (by positivity),
        ← ENNReal.ofReal_mul hA.le] at h0
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA.le hE_nn)).mp h0
    · have h0 := h f ((hsupp_iff f).mp hf)
      have hL_nn : 0 ≤ ∑ x : Group.Noncentral G, |f x| ^ p * (Γ.degree x : ℝ) :=
        Finset.sum_nonneg fun x _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Nat.cast_nonneg _)
      have hE_nn :
          0 ≤ ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2 :=
        Finset.sum_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)
      rw [hdeg_eq f hp_pos, hE_eq f, ENNReal.ofReal_rpow_of_nonneg hL_nn (by positivity),
        ← ENNReal.ofReal_mul hA.le]
      exact ENNReal.ofReal_le_ofReal h0
  have hnash_iff :
      (∃ B > 0, ∀ f : Group.Noncentral G → ℝ, Function.support f ⊆ (Ω : Set (Group.Noncentral G)) →
        (∑' x : Group.Noncentral G, ENNReal.ofReal (|f x| ^ 2 * WeightedGraph.weightedDegree b x)) ^
            (1 + 2 / ν₂) ≤
          ENNReal.ofReal B *
            (∑' q : Group.Noncentral G × Group.Noncentral G,
              ENNReal.ofReal (b q.1 q.2 * (f q.2 - f q.1) ^ 2)) *
            (∑' x : Group.Noncentral G, ENNReal.ofReal (|f x| * WeightedGraph.weightedDegree b x)) ^
              (4 / ν₂)) ↔
      (∃ B > 0, ∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (1 + 2 / ν₂) ≤
          B * (∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) *
            (∑ x : Group.Noncentral G, |f x| * (Γ.degree x : ℝ)) ^ (4 / ν₂)) := by
    refine exists_congr fun B ↦ and_congr_right fun hB ↦
      ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
    · have h0 := h f ((hsupp_iff f).mpr hf)
      have h2 := hdeg_eq f two_pos
      have h1 := hdeg_eq f zero_lt_one
      simp only [Real.rpow_two, Real.rpow_one] at h2 h1
      have hL2_nn : 0 ≤ ∑ x : Group.Noncentral G, |f x| ^ 2 * (Γ.degree x : ℝ) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hL1_nn : 0 ≤ ∑ x : Group.Noncentral G, |f x| * (Γ.degree x : ℝ) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      have hE_nn :
          0 ≤ ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2 :=
        Finset.sum_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)
      rw [h2, h1, hE_eq f, ENNReal.ofReal_rpow_of_nonneg hL2_nn (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hL1_nn (by positivity), ← ENNReal.ofReal_mul hB.le,
        ← ENNReal.ofReal_mul (mul_nonneg hB.le hE_nn)] at h0
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg hB.le hE_nn) (Real.rpow_nonneg hL1_nn _))).mp h0
    · have h0 := h f ((hsupp_iff f).mp hf)
      have h2 := hdeg_eq f two_pos
      have h1 := hdeg_eq f zero_lt_one
      simp only [Real.rpow_two, Real.rpow_one] at h2 h1
      have hL2_nn : 0 ≤ ∑ x : Group.Noncentral G, |f x| ^ 2 * (Γ.degree x : ℝ) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hL1_nn : 0 ≤ ∑ x : Group.Noncentral G, |f x| * (Γ.degree x : ℝ) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      have hE_nn :
          0 ≤ ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2 :=
        Finset.sum_nonneg fun x _ ↦
          Finset.sum_nonneg fun y _ ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)
      rw [h2, h1, hE_eq f, ENNReal.ofReal_rpow_of_nonneg hL2_nn (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hL1_nn (by positivity), ← ENNReal.ofReal_mul hB.le,
        ← ENNReal.ofReal_mul (mul_nonneg hB.le hE_nn)]
      exact ENNReal.ofReal_le_ofReal h0
  exact hsob_iff.symm.trans (heq.trans hnash_iff)

/-- **Corollary 3.2** (`main.tex:281–285`, Dirichlet Sobolev $(\dag)$ and Nash $(\dag\dag)$
inequalities on $\Gamma_G$): for every finite non-commutative group $G$ and every proper subset
$\Omega \subsetneq G \setminus Z(G)$, setting $p = \frac{2\nu_2}{\nu_2 - 2}$ and
$C_G = \bigl(\frac{2(\nu_2 - 1)}{c (\nu_2 - 2)}\bigr)^2 > 0$ with
$c = \mathrm{noncommutingIsoConst}(G)$, both $(\dag)$ and $(\dag\dag)$ hold directly with
constant $C_G$ for every $f : \mathrm{Noncentral}\,G \to \mathbb{R}$ vanishing outside $\Omega$. -/
theorem noncommutingGraph_sobolev_and_nash {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) {Ω : Finset (Group.Noncentral G)} (hΩ : Ω ≠ Finset.univ) :
    let Γ := Group.noncommutingGraph G
    let b := noncommutingWeight G
    let ν₂ := noncommutingRelIsoDimTwo G
    let c := noncommutingIsoConst G
    let p := 2 * ν₂ / (ν₂ - 2)
    let C_G := (2 * (ν₂ - 1) / (c * (ν₂ - 2))) ^ 2
    0 < C_G ∧
      (∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ p * (Γ.degree x : ℝ)) ^ (2 / p) ≤
          C_G * ∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) ∧
      (∀ f : Group.Noncentral G → ℝ, (∀ x ∉ Ω, f x = 0) →
        (∑ x : Group.Noncentral G, |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (1 + 2 / ν₂) ≤
          C_G * (∑ x : Group.Noncentral G, ∑ y : Group.Noncentral G, b x y * (f y - f x) ^ 2) *
            (∑ x : Group.Noncentral G, |f x| * (Γ.degree x : ℝ)) ^ (4 / ν₂)) := by
  dsimp only
  let Γ := Group.noncommutingGraph G
  let b := noncommutingWeight G
  let hb := isGraphWeight_noncommutingWeight G
  let ν₂ := noncommutingRelIsoDimTwo G
  let c := noncommutingIsoConst G
  let p := 2 * ν₂ / (ν₂ - 2)
  let v₀ := 1 + ∑ x ∈ Ω, (Γ.degree x : ℝ)
  have hν_gt2 : 2 < ν₂ := by linarith [three_le_noncommutingRelIsoDimTwo hG]
  have hν1_pos : 0 < ν₂ - 1 := by linarith
  have hν2_pos : 0 < ν₂ - 2 := sub_pos.mpr hν_gt2
  have hp_pos : 0 < p := div_pos (by linarith) hν2_pos
  have hc_pos : 0 < c := noncommutingIsoConst_pos hG
  have hv₀_pos : 0 < v₀ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _)
  have hiso : ∀ S : Finset (Group.Noncentral G), WeightedGraph.vertexMeasure b S ≤ v₀ →
      c * (WeightedGraph.vertexMeasure b S) ^ (1 - 1 / ν₂) ≤
        WeightedGraph.edgeBoundaryMeasure b S :=
    fun S hS ↦ isoperimetric_noncommutingGraph hG S
      (proper_subset_of_vertexMeasure_le_one_add hΩ hS)
  have hCG_pos : 0 < (2 * (ν₂ - 1) / (c * (ν₂ - 2))) ^ 2 := by positivity
  refine ⟨hCG_pos, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have hμ_le : WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support ≤ v₀ := by
      calc WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support
          ≤ WeightedGraph.vertexMeasure b Ω := WeightedGraph.vertexMeasure_mono hb
            (Finset.coe_subset.mp ((support_subset_iff_forall_notMem_eq_zero Ω f).mpr hf))
        _ = ∑ x ∈ Ω, (Γ.degree x : ℝ) := vertexMeasure_noncommutingWeight G Ω
        _ ≤ v₀ := by dsimp only [v₀]; linarith
    have hsob := WeightedGraph.dirichlet_l2_sobolev_of_isoperimetry hb hc_pos hv₀_pos hν_gt2 hiso
      hμ_le
    rwa [fintype_finsupp_deg_norm_eq f hp_pos, fintype_finsupp_energy_eq b f] at hsob
  · have hμ_le : WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support ≤ v₀ := by
      calc WeightedGraph.vertexMeasure b (Finsupp.equivFunOnFinite.symm f).support
          ≤ WeightedGraph.vertexMeasure b Ω := WeightedGraph.vertexMeasure_mono hb
            (Finset.coe_subset.mp ((support_subset_iff_forall_notMem_eq_zero Ω f).mpr hf))
        _ = ∑ x ∈ Ω, (Γ.degree x : ℝ) := vertexMeasure_noncommutingWeight G Ω
        _ ≤ v₀ := by dsimp only [v₀]; linarith
    have hnash := WeightedGraph.nash_of_isoperimetry hb hc_pos hv₀_pos hν_gt2 hiso hμ_le
    have h2 := fintype_finsupp_deg_norm_eq f two_pos
    have h1 := fintype_finsupp_deg_norm_eq f zero_lt_one
    simp only [Real.rpow_two, Real.rpow_one] at h2 h1
    rwa [h2, h1, fintype_finsupp_energy_eq b f] at hnash

/-- **Concrete Sobolev and Nash inequalities on `QuaternionGroup 2` ($Q_8$)**: on the $4$-regular
noncommuting graph $\Gamma_{Q_8}$, the relative isoperimetric dimension is $\nu_2 = 4$, the Sobolev
exponent is $p = \frac{2 \cdot 4}{4 - 2} = 4$, and for every proper subset
$\Omega \subsetneq \mathrm{Noncentral}(Q_8)$, both $(\dag)$ and $(\dag\dag)$ hold with an explicit
positive constant for all functions vanishing outside $\Omega$. -/
theorem q8_sobolev_and_nash {Ω : Finset (Group.Noncentral (QuaternionGroup 2))}
    (hΩ : Ω ≠ Finset.univ) :
    let Γ := Group.noncommutingGraph (QuaternionGroup 2)
    let b := noncommutingWeight (QuaternionGroup 2)
    noncommutingRelIsoDimTwo (QuaternionGroup 2) = 4 ∧
      ∃ C > 0,
        (∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (QuaternionGroup 2),
              |f x| ^ (4 : ℝ) * (Γ.degree x : ℝ)) ^ (1 / (2 : ℝ)) ≤
            C * ∑ x : Group.Noncentral (QuaternionGroup 2),
              ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) ∧
        (∀ f : Group.Noncentral (QuaternionGroup 2) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (QuaternionGroup 2),
              |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (3 / (2 : ℝ)) ≤
            C * (∑ x : Group.Noncentral (QuaternionGroup 2),
                ∑ y : Group.Noncentral (QuaternionGroup 2), b x y * (f y - f x) ^ 2) *
              (∑ x : Group.Noncentral (QuaternionGroup 2), |f x| * (Γ.degree x : ℝ))) := by
  have hmain := noncommutingGraph_sobolev_and_nash (Group.nonempty_noncentral_iff.mp ⟨q8I⟩) hΩ
  dsimp only at hmain
  rw [noncommutingRelIsoDimTwo_quaternionGroup_two, show (2 : ℝ) * 4 / (4 - 2) = 4 by norm_num,
    show (2 : ℝ) / 4 = 1 / 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    show (4 : ℝ) / 4 = 1 by norm_num] at hmain
  rcases hmain with ⟨hC_pos, hsob, hnash⟩
  refine ⟨noncommutingRelIsoDimTwo_quaternionGroup_two, _, hC_pos, hsob, fun f hf ↦ ?_⟩
  have hn := hnash f hf
  rwa [Real.rpow_one] at hn

/-- **Concrete Sobolev and Nash inequalities on `Equiv.Perm (Fin 3)` ($S_3$)**: on the non-regular
noncommuting graph $\Gamma_{S_3}$ (with vertex degrees $3$ and $4$), the relative isoperimetric
dimension is $\nu_2 = 3$, the Sobolev exponent is $p = \frac{2 \cdot 3}{3 - 2} = 6$, and for every
proper subset $\Omega \subsetneq \mathrm{Noncentral}(S_3)$, both $(\dag)$ and $(\dag\dag)$ hold
with an explicit positive constant for all functions vanishing outside $\Omega$. -/
theorem s3_sobolev_and_nash {Ω : Finset (Group.Noncentral (Equiv.Perm (Fin 3)))}
    (hΩ : Ω ≠ Finset.univ) :
    let Γ := Group.noncommutingGraph (Equiv.Perm (Fin 3))
    let b := noncommutingWeight (Equiv.Perm (Fin 3))
    noncommutingRelIsoDimTwo (Equiv.Perm (Fin 3)) = 3 ∧
      ∃ C > 0,
        (∀ f : Group.Noncentral (Equiv.Perm (Fin 3)) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
              |f x| ^ (6 : ℝ) * (Γ.degree x : ℝ)) ^ (1 / (3 : ℝ)) ≤
            C * ∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
              ∑ y : Group.Noncentral (Equiv.Perm (Fin 3)), b x y * (f y - f x) ^ 2) ∧
        (∀ f : Group.Noncentral (Equiv.Perm (Fin 3)) → ℝ, (∀ x ∉ Ω, f x = 0) →
          (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
              |f x| ^ 2 * (Γ.degree x : ℝ)) ^ (5 / (3 : ℝ)) ≤
            C * (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
                ∑ y : Group.Noncentral (Equiv.Perm (Fin 3)), b x y * (f y - f x) ^ 2) *
              (∑ x : Group.Noncentral (Equiv.Perm (Fin 3)),
                |f x| * (Γ.degree x : ℝ)) ^ (4 / (3 : ℝ))) := by
  have hmain := noncommutingGraph_sobolev_and_nash Group.not_isMulCommutative_perm_fin_three hΩ
  dsimp only at hmain
  rw [noncommutingRelIsoDimTwo_perm_fin3, show (2 : ℝ) * 3 / (3 - 2) = 6 by norm_num,
    show (2 : ℝ) / 6 = 1 / 3 by norm_num,
    show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num] at hmain
  rcases hmain with ⟨hC_pos, hsob, hnash⟩
  exact ⟨noncommutingRelIsoDimTwo_perm_fin3, _, hC_pos, hsob, hnash⟩

end NoncommutingGraphNash

end Papers.arxiv_1502_01287
