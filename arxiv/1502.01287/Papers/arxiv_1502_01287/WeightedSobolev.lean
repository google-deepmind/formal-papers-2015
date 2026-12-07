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

public import PaperLib.Combinatorics.WeightedGraph.Isoperimetry.Sobolev
public import «Papers».arxiv_1502_01287.NoncommutingIsoperimetry

/-!
# Weighted $\ell^p$-Sobolev Inequalities on Graphs and the Noncommuting Graph

This module formalizes the general weighted $\ell^p$-Sobolev inequality $(\flat)$ and its
specialization to the noncommuting graph $\Gamma_G$ of a finite non-commutative group $G$ from
Section 2 of Stefano Nardulli and Francesco G. Russo, *"Two bounds on the noncommuting graph"*,
`arXiv:1502.01287v1` (*Central European Journal of Mathematics* **13** (2015), 273–282), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted and unweighted-RHS $\ell^p$-Sobolev inequalities**: defines the cutoff
   `paperSobolevCutoff` and explicit gradient constant `paperSobolevConst`, derives the weighted
   $\ell^p$-Sobolev inequality $(\flat)$ from universal small-volume subset isoperimetry, proves the
   literal unweighted-RHS inequality whenever $\mu_x \ge 1$, and establishes counterexamples on
   $\Gamma_{Q_8}$ refuting existential subset quantification and small-weight unweighted norms.
2. **Specialization to $\Gamma_G$**: combines `weighted_lp_sobolev_of_isoperimetry` and
   `unweighted_rhs_lp_sobolev_of_isoperimetry` with `isoperimetric_noncommutingGraph` at the
   threshold $v_0 = 1 + \sum_{x \in \Omega} \deg_{\Gamma_G}(x)$ for every proper subset
   $\Omega \subsetneq G \setminus Z(G)$, paired with a counterexample at $\Omega = G \setminus Z(G)$
   on $\Gamma_{Q_8}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_1502_01287`:

- **Cutoff and Sobolev constant in $(\flat)$**: `paperSobolevCutoff`,
  `sobolevCutoff_le_paperSobolevCutoff`, `paperSobolevConst`, `paperSobolevConst_pos`.
- **Weighted and unweighted-RHS $\ell^p$-Sobolev inequalities and sharpness witnesses**:
  `weighted_lp_sobolev_of_isoperimetry`, `unweighted_rhs_lp_sobolev_of_isoperimetry`,
  `not_sobolev_of_exists_subset_q8`, `not_unweighted_rhs_sobolev_small_weight_q8`.
- **$\ell^p$-Sobolev inequalities on $\Gamma_G$**: `proper_subset_of_vertexMeasure_le_one_add`,
  `noncommutingGraph_lp_sobolev`, `noncommutingGraph_lp_sobolev_unweighted_rhs`,
  `not_noncommutingGraph_lp_sobolev_univ_q8`.

## Source correspondence

- `main.tex` (`arXiv:1502.01287v1`):
  - Section 2, Theorem 2.3 (`main.tex:118–125`): `paperSobolevCutoff`, `paperSobolevConst`,
    `weighted_lp_sobolev_of_isoperimetry`, `unweighted_rhs_lp_sobolev_of_isoperimetry`.
  - Section 2, Corollary 2.8 (lines 168–169): `noncommutingGraph_lp_sobolev`,
    `noncommutingGraph_lp_sobolev_unweighted_rhs`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for full discussion:

1. **Theorem 2.3 (lines 118–125)**:
   - Universal small-volume subset isoperimetry for all finite $\Omega \subseteq V$ with
     $\mu(\Omega) \le v_0$ (as in Chung–Grigor'yan–Yau, Theorem 7.6) and $1 \le p < n$ are needed;
     existential quantification over a single subset is refuted on $\Gamma_{Q_8}$ by
     `not_sobolev_of_exists_subset_q8`.
   - In general weighted graphs the $\ell^{np/(n-p)}$ norm in $(\flat)$ carries vertex weights
     $\mu_x$ (`weighted_lp_sobolev_of_isoperimetry`), and dominates the unweighted sum when
     $\mu_x \ge 1$ (`unweighted_rhs_lp_sobolev_of_isoperimetry`); without $\mu_x \ge 1$, the
     unweighted bound fails on scaled $\Gamma_{Q_8}$
     (`not_unweighted_rhs_sobolev_small_weight_q8`).
2. **Corollary 2.8 (lines 168–169)**: With $v_0 = 1 + \sum_{x \in \Omega} \deg(x)$, $(\flat)$ holds
   for every proper subset $\Omega \subsetneq G \setminus Z(G)$ (`noncommutingGraph_lp_sobolev`,
   `noncommutingGraph_lp_sobolev_unweighted_rhs`), whereas at $\Omega = G \setminus Z(G)$ constant
   functions satisfy $\mu(\mathrm{supp}\,f) < v_0$ and violate $(\flat)$
   (`not_noncommutingGraph_lp_sobolev_univ_q8`).
-/

public section

namespace Papers.arxiv_1502_01287

open PaperLib

/-! ### Section 2: Weighted $\ell^p$-Sobolev Inequality $(\flat)$ -/

section WeightedSobolev

variable {X : Type*}

/-- The small-volume Sobolev cutoff factor from $(\flat)$: $0$ when $\mu(\Omega_0) \le v_0$, and
$v_0^{-1} \mu(\Omega_0)^{1 - 1 / n}$ when $\mu(\Omega_0) > v_0$. -/
noncomputable def paperSobolevCutoff (b : X → X → ℝ) (v₀ n : ℝ) (Ω₀ : Finset X) : ℝ :=
  if WeightedGraph.vertexMeasure b Ω₀ ≤ v₀ then 0
  else v₀⁻¹ * (WeightedGraph.vertexMeasure b Ω₀) ^ (1 - 1 / n)

lemma paperSobolevCutoff_def (b : X → X → ℝ) (v₀ n : ℝ) (Ω₀ : Finset X) :
    paperSobolevCutoff b v₀ n Ω₀ =
      if WeightedGraph.vertexMeasure b Ω₀ ≤ v₀ then 0
      else v₀⁻¹ * (WeightedGraph.vertexMeasure b Ω₀) ^ (1 - 1 / n) := by
  rfl

@[simp, grind =]
lemma paperSobolevCutoff_of_le {b : X → X → ℝ} {v₀ n : ℝ} {Ω₀ : Finset X}
    (h : WeightedGraph.vertexMeasure b Ω₀ ≤ v₀) :
    paperSobolevCutoff b v₀ n Ω₀ = 0 := by
  simp [paperSobolevCutoff_def, h]

@[simp, grind =]
lemma paperSobolevCutoff_of_gt {b : X → X → ℝ} {v₀ n : ℝ} {Ω₀ : Finset X}
    (h : v₀ < WeightedGraph.vertexMeasure b Ω₀) :
    paperSobolevCutoff b v₀ n Ω₀ =
      v₀⁻¹ * (WeightedGraph.vertexMeasure b Ω₀) ^ (1 - 1 / n) := by
  simp [paperSobolevCutoff_def, h.not_ge]

lemma paperSobolevCutoff_nonneg {b : X → X → ℝ} {v₀ n : ℝ} (hv₀ : 0 ≤ v₀) (Ω₀ : Finset X) :
    0 ≤ paperSobolevCutoff b v₀ n Ω₀ := by
  by_cases h : WeightedGraph.vertexMeasure b Ω₀ ≤ v₀
  · rw [paperSobolevCutoff_of_le h]
  · push Not at h
    rw [paperSobolevCutoff_of_gt h]
    exact mul_nonneg (inv_nonneg.mpr hv₀) (Real.rpow_nonneg (hv₀.trans_lt h).le _)

/-- For $v_0 > 0$ and $n > 1$, the sharp cutoff $v_0^{-1/n} \mathbf{1}_{\{\mu(\Omega_0) > v_0\}}$ is
bounded above by `paperSobolevCutoff b v₀ n Ω₀`. -/
theorem sobolevCutoff_le_paperSobolevCutoff (b : X → X → ℝ) {v₀ n : ℝ} (hv₀ : 0 < v₀)
    (hn : 1 < n) (Ω₀ : Finset X) :
    WeightedGraph.sobolevCutoff v₀ n (WeightedGraph.vertexMeasure b Ω₀) ≤
      paperSobolevCutoff b v₀ n Ω₀ := by
  by_cases h : WeightedGraph.vertexMeasure b Ω₀ ≤ v₀
  · rw [WeightedGraph.sobolevCutoff_of_le h, paperSobolevCutoff_of_le h]
  · push Not at h
    rw [paperSobolevCutoff_of_gt h]
    exact WeightedGraph.sobolevCutoff_le_inv_mul_rpow h hv₀ hn

/-- Explicit gradient Sobolev constant
$C(n, p) = \frac{p (n - 1)}{(n - p) 2^{1 + 1 / n - 1 / p}}$ in $(\flat)$. -/
noncomputable def paperSobolevConst (n p : ℝ) : ℝ :=
  p * (n - 1) / ((n - p) * (2 : ℝ) ^ (1 + 1 / n - 1 / p))

lemma paperSobolevConst_def (n p : ℝ) :
    paperSobolevConst n p = p * (n - 1) / ((n - p) * (2 : ℝ) ^ (1 + 1 / n - 1 / p)) := by
  rfl

/-- Strict positivity of `paperSobolevConst n p` in the Sobolev regime $1 \le p < n$ and $n > 1$. -/
theorem paperSobolevConst_pos {n p : ℝ} (hn : 1 < n) (hp1 : 1 ≤ p) (hpn : p < n) :
    0 < paperSobolevConst n p := by
  rw [paperSobolevConst_def]
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hnp : 0 < n - p := sub_pos.mpr hpn
  exact div_pos (mul_pos hp_pos hn1) (mul_pos hnp (Real.rpow_pos_of_pos two_pos _))

/-- **Theorem 2.3** (`main.tex:118–125`, label: `sob1`, weighted $\ell^p$-Sobolev inequality from
small-volume subset isoperimetry): on any locally summable weighted graph $(X, b)$ with $c > 0$,
$v_0 > 0$, $1 \le p < n$, and $n > 1$, if every finite vertex subset $\Omega \subseteq X$ of measure
$\mu(\Omega) \le v_0$ satisfies $\sigma(\partial\Omega) \ge c\,\mu(\Omega)^{1 - 1/n}$, then every
finitely supported function $f : X \to_0 \mathbb{R}$ satisfies the weighted $\ell^p$-Sobolev
inequality $(\flat)$ with explicit constant `paperSobolevConst n p` and cutoff
`paperSobolevCutoff b v₀ n f.support`. -/
theorem weighted_lp_sobolev_of_isoperimetry {b : X → X → ℝ} (hb : WeightedGraph.IsGraphWeight b)
    {c v₀ n p : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀) (hn : 1 < n) (hp1 : 1 ≤ p) (hpn : p < n)
    (hiso : ∀ Ω : Finset X, WeightedGraph.vertexMeasure b Ω ≤ v₀ →
      c * (WeightedGraph.vertexMeasure b Ω) ^ (1 - 1 / n) ≤ WeightedGraph.edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    c / (2 : ℝ) ^ (1 + 1 / n - 1 / p) *
        (∑ x ∈ f.support,
          |f x| ^ (n * p / (n - p)) * WeightedGraph.weightedDegree b x) ^
            ((n - p) / (n * p)) ≤
      paperSobolevConst n p *
          (∑' r : X × X, b r.1 r.2 * |f r.2 - f r.1| ^ p) ^ (1 / p) +
        c * paperSobolevCutoff b v₀ n f.support *
          (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (1 / p) := by
  have hbase := WeightedGraph.lp_sobolev_of_isoperimetry hb hc hv₀ hn hp1 hpn hiso f
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hexp_pos : 0 < 1 + 1 / n - 1 / p := by
    have hinv_p : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1
    have hinv_n : 0 < 1 / n := one_div_pos.mpr hn_pos
    linarith
  set twoPow : ℝ := (2 : ℝ) ^ (1 + 1 / n - 1 / p)
  have htwo_gt1 : 1 < twoPow := Real.one_lt_rpow one_lt_two hexp_pos
  have htwo_pos : 0 < twoPow := zero_lt_one.trans htwo_gt1
  have hswap : (∑' r : X × X, b r.1 r.2 * |f r.1 - f r.2| ^ p) =
      ∑' r : X × X, b r.1 r.2 * |f r.2 - f r.1| ^ p :=
    tsum_congr fun r ↦ by rw [abs_sub_comm]
  rw [hswap] at hbase
  set Q : ℝ := ∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * WeightedGraph.weightedDegree b x
  set E : ℝ := ∑' r : X × X, b r.1 r.2 * |f r.2 - f r.1| ^ p
  set Lp : ℝ := ∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x
  have hLp_nn : 0 ≤ Lp ^ (1 / p) := Real.rpow_nonneg
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (WeightedGraph.weightedDegree_nonneg hb x)) _
  have hK₀_nn : 0 ≤ WeightedGraph.sobolevCutoff v₀ n (WeightedGraph.vertexMeasure b f.support) :=
    WeightedGraph.sobolevCutoff_nonneg hv₀.le
  have hdiv := (div_le_div_iff_of_pos_right htwo_pos).mpr hbase
  have hlhs : c * Q ^ ((n - p) / (n * p)) / twoPow =
      c / twoPow * Q ^ ((n - p) / (n * p)) := by ring
  have hrhs1 : p * (n - 1) / (n - p) * E ^ (1 / p) / twoPow =
      paperSobolevConst n p * E ^ (1 / p) := by
    rw [paperSobolevConst_def, mul_div_right_comm, div_div]
  have hrhs2 :
      c * WeightedGraph.sobolevCutoff v₀ n (WeightedGraph.vertexMeasure b f.support) *
          Lp ^ (1 / p) / twoPow ≤
        c * paperSobolevCutoff b v₀ n f.support * Lp ^ (1 / p) := by
    have h1 :
        c * WeightedGraph.sobolevCutoff v₀ n (WeightedGraph.vertexMeasure b f.support) *
            Lp ^ (1 / p) / twoPow ≤
          c * WeightedGraph.sobolevCutoff v₀ n (WeightedGraph.vertexMeasure b f.support) *
            Lp ^ (1 / p) :=
      div_le_self (mul_nonneg (mul_nonneg hc.le hK₀_nn) hLp_nn) htwo_gt1.le
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sobolevCutoff_le_paperSobolevCutoff b hv₀ hn f.support) hc.le)
      hLp_nn)
  rw [add_div, hlhs, hrhs1] at hdiv
  exact hdiv.trans (add_le_add_right hrhs2 _)

/-- **Theorem 2.3** (`main.tex:118–125`, label: `sob1`, unweighted-RHS $\ell^p$-Sobolev inequality
$(\flat)$ under $\deg_b(x) \ge 1$): when every vertex has weighted degree at least $1$, the weighted
$\ell^{np/(n-p)}$ norm dominates the unweighted $\ell^{np/(n-p)}$ norm, yielding the literal
unweighted lower bound of $(\flat)$. -/
theorem unweighted_rhs_lp_sobolev_of_isoperimetry {b : X → X → ℝ}
    (hb : WeightedGraph.IsGraphWeight b) {c v₀ n p : ℝ} (hc : 0 < c) (hv₀ : 0 < v₀)
    (hn : 1 < n) (hp1 : 1 ≤ p) (hpn : p < n)
    (hdeg : ∀ x : X, 1 ≤ WeightedGraph.weightedDegree b x)
    (hiso : ∀ Ω : Finset X, WeightedGraph.vertexMeasure b Ω ≤ v₀ →
      c * (WeightedGraph.vertexMeasure b Ω) ^ (1 - 1 / n) ≤ WeightedGraph.edgeBoundaryMeasure b Ω)
    (f : X →₀ ℝ) :
    c / (2 : ℝ) ^ (1 + 1 / n - 1 / p) *
        (∑ x ∈ f.support, |f x| ^ (n * p / (n - p))) ^ ((n - p) / (n * p)) ≤
      paperSobolevConst n p *
          (∑' r : X × X, b r.1 r.2 * |f r.2 - f r.1| ^ p) ^ (1 / p) +
        c * paperSobolevCutoff b v₀ n f.support *
          (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hnp_pos : 0 < n - p := sub_pos.mpr hpn
  have hsum_le : ∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) ≤
      ∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * WeightedGraph.weightedDegree b x :=
    Finset.sum_le_sum fun x _ ↦
      le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg (f x)) _) (hdeg x)
  have hrpow_le :
      (∑ x ∈ f.support, |f x| ^ (n * p / (n - p))) ^ ((n - p) / (n * p)) ≤
        (∑ x ∈ f.support, |f x| ^ (n * p / (n - p)) * WeightedGraph.weightedDegree b x) ^
          ((n - p) / (n * p)) :=
    Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) _)
      hsum_le (div_pos hnp_pos (mul_pos hn_pos hp_pos)).le
  exact (mul_le_mul_of_nonneg_left hrpow_le
    (div_nonneg hc.le (Real.rpow_pos_of_pos two_pos _).le)).trans
    (weighted_lp_sobolev_of_isoperimetry hb hc hv₀ hn hp1 hpn hiso f)

end WeightedSobolev

/-! ### Sharpness Counterexamples for $(\flat)$ on $\Gamma_{Q_8}$ -/

section Section2Counterexamples

private lemma q8_weightedDegree_eq_four (x : Group.Noncentral (QuaternionGroup 2)) :
    WeightedGraph.weightedDegree (noncommutingWeight (QuaternionGroup 2)) x = 4 := by
  rw [weightedDegree_noncommutingWeight,
    QuaternionGroup.isRegularOfDegree_noncommutingGraph_two x]
  norm_num

private lemma q8_vertexMeasure_eq_four_mul_card
    (Ω : Finset (Group.Noncentral (QuaternionGroup 2))) :
    WeightedGraph.vertexMeasure (noncommutingWeight (QuaternionGroup 2)) Ω =
      4 * (Ω.card : ℝ) := by
  rw [WeightedGraph.vertexMeasure_def,
    Finset.sum_congr rfl fun x _ ↦ q8_weightedDegree_eq_four x,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Counterexample to existential subset quantification in $(\flat)$ on $\Gamma_{Q_8}$**: for any
$0 < c \le 1$, the noncommuting graph of `QuaternionGroup 2` possesses a nonempty finite subset
$\Omega$ of vertex measure $\mu(\Omega) = 4 < 25$ satisfying
$\sigma(\partial\Omega) \ge c\,\mu(\Omega)^{1 - 1/4}$, yet at $v_0 = 25$, $n = 4$, $p = 2$, every
constant $C \in \mathbb{R}$ fails $(\flat)$ at the constant function $f \equiv 1$ (where
$\mu(\mathrm{supp}\,f) = 24 \le 25$, so `paperSobolevCutoff` vanishes alongside the gradient). -/
theorem not_sobolev_of_exists_subset_q8 {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    let b := noncommutingWeight (QuaternionGroup 2)
    (∃ Ω : Finset (Group.Noncentral (QuaternionGroup 2)),
      Ω.Nonempty ∧
      WeightedGraph.vertexMeasure b Ω < 25 ∧
      c * (WeightedGraph.vertexMeasure b Ω) ^ (1 - 1 / (4 : ℝ)) ≤
        WeightedGraph.edgeBoundaryMeasure b Ω) ∧
    ∀ C : ℝ, ¬ ∀ f : Group.Noncentral (QuaternionGroup 2) →₀ ℝ,
      c / (2 : ℝ) ^ (1 + 1 / (4 : ℝ) - 1 / (2 : ℝ)) *
          (∑ x ∈ f.support, |f x| ^ ((4 : ℝ) * 2 / (4 - 2))) ^
            ((4 - (2 : ℝ)) / (4 * 2)) ≤
        C * (∑' r : Group.Noncentral (QuaternionGroup 2) ×
                Group.Noncentral (QuaternionGroup 2),
              b r.1 r.2 * |f r.2 - f r.1| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
          c * paperSobolevCutoff b 25 4 f.support *
            (∑ x ∈ f.support, |f x| ^ (2 : ℝ) * WeightedGraph.weightedDegree b x) ^
              (1 / (2 : ℝ)) := by
  let b := noncommutingWeight (QuaternionGroup 2)
  let hb := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
  refine ⟨⟨{q8J}, Finset.singleton_nonempty _, ?_, ?_⟩, fun C hall ↦ ?_⟩
  · rw [WeightedGraph.vertexMeasure_singleton, q8_weightedDegree_eq_four]
    norm_num
  · rw [WeightedGraph.vertexMeasure_singleton, WeightedGraph.edgeBoundaryMeasure_singleton hb,
      q8_weightedDegree_eq_four]
    have hpow : (4 : ℝ) ^ (1 - 1 / (4 : ℝ)) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 4)
    calc c * (4 : ℝ) ^ (1 - 1 / (4 : ℝ))
        ≤ 1 * 4 := mul_le_mul hc_le hpow (by positivity) zero_le_one
      _ = 4 := one_mul 4
  · let f : Group.Noncentral (QuaternionGroup 2) →₀ ℝ :=
      Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
    have hf_apply : ∀ x, f x = 1 := fun _ ↦ rfl
    have hf_supp : f.support = Finset.univ := by ext x; simp [hf_apply]
    have hspec := hall f
    have hμ_supp : WeightedGraph.vertexMeasure b f.support ≤ 25 := by
      rw [hf_supp, q8_vertexMeasure_eq_four_mul_card, Finset.card_univ,
        QuaternionGroup.fintypeCard_noncentral_two]
      norm_num
    have hgrad0 : (∑' r : Group.Noncentral (QuaternionGroup 2) ×
          Group.Noncentral (QuaternionGroup 2), b r.1 r.2 * |f r.2 - f r.1| ^ (2 : ℝ)) = 0 := by
      simp [hf_apply]
    have hlhs_sum : ∑ x ∈ f.support, |f x| ^ ((4 : ℝ) * 2 / (4 - 2)) = 6 := by
      rw [hf_supp, Finset.sum_congr rfl fun x _ ↦ by rw [hf_apply, abs_one, Real.one_rpow]]
      simp [QuaternionGroup.fintypeCard_noncentral_two]
    rw [hgrad0, Real.zero_rpow (by norm_num), mul_zero, zero_add,
      paperSobolevCutoff_of_le hμ_supp, mul_zero, zero_mul, hlhs_sum] at hspec
    have hlhs_pos : 0 < c / (2 : ℝ) ^ (1 + 1 / (4 : ℝ) - 1 / (2 : ℝ)) *
        (6 : ℝ) ^ ((4 - (2 : ℝ)) / (4 * 2)) :=
      mul_pos (div_pos hc_pos (Real.rpow_pos_of_pos two_pos _))
        (Real.rpow_pos_of_pos (by norm_num) _)
    linarith

/-- **Counterexample to unweighted-RHS $(\flat)$ without $\deg_b(x) \ge 1$ on scaled
$\Gamma_{Q_8}$**: for every $C > 0$, there exists $\varepsilon > 0$ such that the scaled weight
$b_\varepsilon = \varepsilon \cdot b_{\Gamma_{Q_8}}$ satisfies universal small-volume isoperimetry
at $v_0 = 4\varepsilon$, $n = 4$, $c = \varepsilon^{1/4}$, yet violates the unweighted-RHS
inequality $(\flat)$ at $p = 2$ with constant $C$. -/
theorem not_unweighted_rhs_sobolev_small_weight_q8 {C : ℝ} (hC : 0 < C) :
    let b₀ := noncommutingWeight (QuaternionGroup 2)
    ∃ ε > 0,
      let bε : Group.Noncentral (QuaternionGroup 2) →
          Group.Noncentral (QuaternionGroup 2) → ℝ := fun x y ↦ ε * b₀ x y
      let c := ε ^ (1 / (4 : ℝ))
      let v₀ := 4 * ε
      WeightedGraph.IsGraphWeight bε ∧
      (∀ Ω : Finset (Group.Noncentral (QuaternionGroup 2)),
        WeightedGraph.vertexMeasure bε Ω ≤ v₀ →
           c * (WeightedGraph.vertexMeasure bε Ω) ^ (1 - 1 / (4 : ℝ)) ≤
            WeightedGraph.edgeBoundaryMeasure bε Ω) ∧
      ¬ (∀ f : Group.Noncentral (QuaternionGroup 2) →₀ ℝ,
        c / (2 : ℝ) ^ (1 + 1 / (4 : ℝ) - 1 / (2 : ℝ)) *
            (∑ x ∈ f.support, |f x| ^ ((4 : ℝ) * 2 / (4 - 2))) ^
              ((4 - (2 : ℝ)) / (4 * 2)) ≤
          C * (∑' r : Group.Noncentral (QuaternionGroup 2) ×
                  Group.Noncentral (QuaternionGroup 2),
                bε r.1 r.2 * |f r.2 - f r.1| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) +
            c * paperSobolevCutoff bε v₀ 4 f.support *
              (∑ x ∈ f.support, |f x| ^ (2 : ℝ) * WeightedGraph.weightedDegree bε x) ^
                (1 / (2 : ℝ))) := by
  let b₀ := noncommutingWeight (QuaternionGroup 2)
  let hb₀ := isGraphWeight_noncommutingWeight (QuaternionGroup 2)
  have hC1_pos : 0 < C + 1 := add_pos hC zero_lt_one
  let t : ℝ := 1 / (24 * (C + 1))
  have ht_pos : 0 < t := div_pos zero_lt_one (mul_pos (by norm_num) hC1_pos)
  let ε : ℝ := t ^ (4 : ℕ)
  have hε_pos : 0 < ε := pow_pos ht_pos 4
  refine ⟨ε, hε_pos, hb₀.smul hε_pos.le, ?_, ?_⟩
  · intro Ω hΩ
    rw [WeightedGraph.vertexMeasure_smul_weight, q8_vertexMeasure_eq_four_mul_card] at hΩ ⊢
    rw [WeightedGraph.edgeBoundaryMeasure_smul_weight]
    have hcard_le1 : Ω.card ≤ 1 := by
      by_contra hgt
      have h2 : (2 : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast (show 2 ≤ Ω.card by omega)
      nlinarith
    interval_cases hcard : Ω.card
    · obtain rfl : Ω = ∅ := Finset.card_eq_zero.mp hcard
      simp only [Nat.cast_zero, mul_zero, WeightedGraph.edgeBoundaryMeasure_empty]
      rw [Real.zero_rpow (by norm_num), mul_zero]
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Nat.cast_one, mul_one,
        WeightedGraph.edgeBoundaryMeasure_singleton hb₀, q8_weightedDegree_eq_four]
      have hrpow_mul : ε ^ (1 / (4 : ℝ)) * (ε * 4) ^ (1 - 1 / (4 : ℝ)) =
          (4 : ℝ) ^ (3 / (4 : ℝ)) * ε := by
        rw [Real.mul_rpow hε_pos.le (by norm_num),
          show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
        calc ε ^ (1 / (4 : ℝ)) * (ε ^ (3 / (4 : ℝ)) * (4 : ℝ) ^ (3 / (4 : ℝ)))
            = (4 : ℝ) ^ (3 / (4 : ℝ)) * (ε ^ (1 / (4 : ℝ)) * ε ^ (3 / (4 : ℝ))) := by ring
          _ = (4 : ℝ) ^ (3 / (4 : ℝ)) * ε := by
              rw [← Real.rpow_add hε_pos, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one]
      have h4_le : (4 : ℝ) ^ (3 / (4 : ℝ)) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 4)
      rw [hrpow_mul, mul_comm ε 4]
      exact mul_le_mul_of_nonneg_right h4_le hε_pos.le
  · intro hall
    let bε : Group.Noncentral (QuaternionGroup 2) →
        Group.Noncentral (QuaternionGroup 2) → ℝ := fun x y ↦ ε * b₀ x y
    let f : Group.Noncentral (QuaternionGroup 2) →₀ ℝ := Finsupp.single q8J 1
    have hf_supp : f.support = {q8J} := by ext z; simp [f]
    have hspec := hall f
    have hμ_le : WeightedGraph.vertexMeasure bε f.support ≤ 4 * ε := by
      rw [hf_supp, WeightedGraph.vertexMeasure_smul_weight, WeightedGraph.vertexMeasure_singleton,
        q8_weightedDegree_eq_four, mul_comm]
    rw [paperSobolevCutoff_of_le hμ_le, mul_zero, zero_mul, add_zero] at hspec
    have hlhs_one : (∑ x ∈ f.support, |f x| ^ ((4 : ℝ) * 2 / (4 - 2))) ^
        ((4 - (2 : ℝ)) / (4 * 2)) = 1 := by
      rw [hf_supp, Finset.sum_singleton, Finsupp.single_eq_same, abs_one, Real.one_rpow,
        Real.one_rpow]
    have hc_eq : ε ^ (1 / (4 : ℝ)) = t := by
      dsimp only [ε]
      rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht_pos.le]
      norm_num
    have htwo_le : (2 : ℝ) ^ (1 + 1 / (4 : ℝ) - 1 / (2 : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
    have hlhs_ge : t / 2 ≤ ε ^ (1 / (4 : ℝ)) / (2 : ℝ) ^ (1 + 1 / (4 : ℝ) - 1 / (2 : ℝ)) *
        (∑ x ∈ f.support, |f x| ^ ((4 : ℝ) * 2 / (4 - 2))) ^ ((4 - (2 : ℝ)) / (4 * 2)) := by
      rw [hlhs_one, mul_one, hc_eq]
      exact div_le_div_of_nonneg_left ht_pos.le (Real.rpow_pos_of_pos two_pos _) htwo_le
    have hf_bounds : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z ↦ by
      dsimp only [f]; rw [Finsupp.single_apply]; split_ifs <;> norm_num
    set Eε : ℝ := ∑' r : Group.Noncentral (QuaternionGroup 2) ×
      Group.Noncentral (QuaternionGroup 2), bε r.1 r.2 * |f r.2 - f r.1| ^ (2 : ℝ)
    have hgrad_le : Eε ≤ 36 * ε := by
      dsimp only [Eε]
      rw [tsum_fintype]
      calc ∑ r : Group.Noncentral (QuaternionGroup 2) × Group.Noncentral (QuaternionGroup 2),
              bε r.1 r.2 * |f r.2 - f r.1| ^ (2 : ℝ)
          ≤ ∑ _r : Group.Noncentral (QuaternionGroup 2) × Group.Noncentral (QuaternionGroup 2),
              ε := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hb₀_le1 : b₀ r.1 r.2 ≤ 1 := by
              dsimp only [b₀]
              rw [noncommutingWeight_apply, WeightedGraph.simpleGraphWeight_eq_ite]
              split_ifs <;> norm_num
            have hbε_le : bε r.1 r.2 ≤ ε :=
              (mul_le_mul_of_nonneg_left hb₀_le1 hε_pos.le).trans_eq (mul_one ε)
            have habs_le1 : |f r.2 - f r.1| ≤ 1 := abs_le.mpr
              ⟨by linarith [(hf_bounds r.2).1, (hf_bounds r.1).2],
               by linarith [(hf_bounds r.2).2, (hf_bounds r.1).1]⟩
            have hsq_le1 : |f r.2 - f r.1| ^ (2 : ℝ) ≤ 1 :=
              (Real.rpow_le_rpow (abs_nonneg _) habs_le1 (by norm_num)).trans_eq (Real.one_rpow 2)
            exact (mul_le_mul hbε_le hsq_le1 (by positivity) hε_pos.le).trans_eq (mul_one ε)
        _ = 36 * ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              QuaternionGroup.fintypeCard_noncentral_two, nsmul_eq_mul]
            norm_num
    have hrhs_le : C * Eε ^ (1 / (2 : ℝ)) ≤ 6 * C * t ^ 2 := by
      have hnn : 0 ≤ Eε :=
        tsum_nonneg fun r ↦ mul_nonneg (mul_nonneg hε_pos.le (hb₀.nonneg r.1 r.2))
          (Real.rpow_nonneg (abs_nonneg _) _)
      have hroot : Eε ^ (1 / (2 : ℝ)) ≤ 6 * t ^ 2 := by
        calc Eε ^ (1 / (2 : ℝ))
            ≤ (36 * ε) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow hnn hgrad_le (by norm_num)
          _ = ((6 * t ^ 2) ^ (2 : ℕ) : ℝ) ^ (1 / (2 : ℝ)) := by
              congr 1; dsimp only [ε]; ring
          _ = 6 * t ^ 2 := by
              rw [← Real.rpow_natCast (6 * t ^ 2) 2, ← Real.rpow_mul (by positivity)]
              norm_num
      calc C * Eε ^ (1 / (2 : ℝ))
          ≤ C * (6 * t ^ 2) := mul_le_mul_of_nonneg_left hroot hC.le
        _ = 6 * C * t ^ 2 := by ring
    have hstrict : 6 * C * t ^ 2 < t / 2 := by
      have h6Ct : 6 * C * t < 1 / 2 := by
        dsimp only [t]
        rw [mul_one_div, div_lt_iff₀ (mul_pos (by norm_num) hC1_pos)]
        linarith
      calc 6 * C * t ^ 2 = (6 * C * t) * t := by ring
        _ < (1 / 2) * t := mul_lt_mul_of_pos_right h6Ct ht_pos
        _ = t / 2 := by ring
    have hspec' : ε ^ (1 / (4 : ℝ)) / (2 : ℝ) ^ (1 + 1 / (4 : ℝ) - 1 / (2 : ℝ)) *
        (∑ x ∈ f.support, |f x| ^ ((4 : ℝ) * 2 / (4 - 2))) ^ ((4 - (2 : ℝ)) / (4 * 2)) ≤
        C * Eε ^ (1 / (2 : ℝ)) := hspec
    linarith [hlhs_ge.trans (hspec'.trans hrhs_le)]

end Section2Counterexamples

/-! ### Section 2: $\ell^p$-Sobolev Inequalities on $\Gamma_G$ -/

section NoncommutingGraphSobolev

/-- On a finite group $G$, if $\Omega \subsetneq G \setminus Z(G)$ is proper, then every subset
$S \subseteq G \setminus Z(G)$ with $\mu(S) \le 1 + \sum_{x \in \Omega} \deg_{\Gamma_G}(x)$ is also
proper ($S \ne \mathrm{univ}$), because every vertex outside $\Omega$ has degree at least $3$. -/
theorem proper_subset_of_vertexMeasure_le_one_add {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {Ω S : Finset (Group.Noncentral G)} (hΩ : Ω ≠ Finset.univ)
    (hS : WeightedGraph.vertexMeasure (noncommutingWeight G) S ≤
      1 + ∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ)) :
    S ≠ Finset.univ := by
  intro hSuniv
  subst hSuniv
  have hz_ex : ∃ z : Group.Noncentral G, z ∉ Ω := by
    by_contra hall
    push Not at hall
    exact hΩ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨z, hz⟩ := hz_ex
  let b := noncommutingWeight G
  let hb := isGraphWeight_noncommutingWeight G
  have hle_univ : WeightedGraph.vertexMeasure b (insert z Ω) ≤
      WeightedGraph.vertexMeasure b Finset.univ :=
    WeightedGraph.vertexMeasure_mono hb (Finset.subset_univ _)
  rw [WeightedGraph.vertexMeasure_insert b hz, weightedDegree_noncommutingWeight,
    vertexMeasure_noncommutingWeight] at hle_univ
  have hz3 : (3 : ℝ) ≤ ((Group.noncommutingGraph G).degree z : ℝ) := by
    exact_mod_cast Group.three_le_degree_noncommutingGraph z
  linarith

/-- **Corollary 2.8** (`main.tex:168–169`, weighted $\ell^p$-Sobolev inequality on $\Gamma_G$ for
proper subsets): for every finite non-commutative group $G$, every proper subset
$\Omega \subsetneq G \setminus Z(G)$, every $1 \le p < \nu_2$, and every
$f : \mathrm{Noncentral}\,G \to_0 \mathbb{R}$, the weighted $\ell^p$-Sobolev inequality holds with
threshold $v_0 = 1 + \sum_{x \in \Omega} \deg_{\Gamma_G}(x)$, dimension $n = \nu_2$, and
isoperimetric constant `noncommutingIsoConst G`. -/
theorem noncommutingGraph_lp_sobolev {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : ¬ IsMulCommutative G) {Ω : Finset (Group.Noncentral G)} (hΩ : Ω ≠ Finset.univ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp_lt : p < noncommutingRelIsoDimTwo G)
    (f : Group.Noncentral G →₀ ℝ) :
    let b := noncommutingWeight G
    let ν₂ := noncommutingRelIsoDimTwo G
    let c := noncommutingIsoConst G
    let v₀ := 1 + ∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ)
    c / (2 : ℝ) ^ (1 + 1 / ν₂ - 1 / p) *
        (∑ x ∈ f.support,
          |f x| ^ (ν₂ * p / (ν₂ - p)) * WeightedGraph.weightedDegree b x) ^
            ((ν₂ - p) / (ν₂ * p)) ≤
      paperSobolevConst ν₂ p *
          (∑' r : Group.Noncentral G × Group.Noncentral G,
            b r.1 r.2 * |f r.2 - f r.1| ^ p) ^ (1 / p) +
        c * paperSobolevCutoff b v₀ ν₂ f.support *
          (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (1 / p) := by
  have hν_gt1 : 1 < noncommutingRelIsoDimTwo G := by
    linarith [three_le_noncommutingRelIsoDimTwo hG]
  have hv₀_pos : 0 < 1 + ∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _)
  exact weighted_lp_sobolev_of_isoperimetry (isGraphWeight_noncommutingWeight G)
    (noncommutingIsoConst_pos hG) hv₀_pos hν_gt1 hp1 hp_lt
    (fun S hS ↦ isoperimetric_noncommutingGraph hG S
      (proper_subset_of_vertexMeasure_le_one_add hΩ hS)) f

/-- **Corollary 2.8** (`main.tex:168–169`, literal unweighted-RHS $\ell^p$-Sobolev inequality
$(\flat)$ on $\Gamma_G$ for proper subsets): since every vertex in $\Gamma_G$ has degree at least
$3 \ge 1$, the literal inequality $(\flat)$ holds for every finite non-commutative group $G$, proper
subset $\Omega \subsetneq G \setminus Z(G)$, and $1 \le p < \nu_2$ with
$v_0 = 1 + \sum_{x \in \Omega} \deg_{\Gamma_G}(x)$. -/
theorem noncommutingGraph_lp_sobolev_unweighted_rhs {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (hG : ¬ IsMulCommutative G) {Ω : Finset (Group.Noncentral G)}
    (hΩ : Ω ≠ Finset.univ) {p : ℝ} (hp1 : 1 ≤ p) (hp_lt : p < noncommutingRelIsoDimTwo G)
    (f : Group.Noncentral G →₀ ℝ) :
    let b := noncommutingWeight G
    let ν₂ := noncommutingRelIsoDimTwo G
    let c := noncommutingIsoConst G
    let v₀ := 1 + ∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ)
    c / (2 : ℝ) ^ (1 + 1 / ν₂ - 1 / p) *
        (∑ x ∈ f.support, |f x| ^ (ν₂ * p / (ν₂ - p))) ^ ((ν₂ - p) / (ν₂ * p)) ≤
      paperSobolevConst ν₂ p *
          (∑' r : Group.Noncentral G × Group.Noncentral G,
            b r.1 r.2 * |f r.2 - f r.1| ^ p) ^ (1 / p) +
        c * paperSobolevCutoff b v₀ ν₂ f.support *
          (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (1 / p) := by
  have hν_gt1 : 1 < noncommutingRelIsoDimTwo G := by
    linarith [three_le_noncommutingRelIsoDimTwo hG]
  have hv₀_pos : 0 < 1 + ∑ x ∈ Ω, ((Group.noncommutingGraph G).degree x : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _)
  have hdeg_ge1 : ∀ x : Group.Noncentral G,
      1 ≤ WeightedGraph.weightedDegree (noncommutingWeight G) x := fun x ↦ by
    rw [weightedDegree_noncommutingWeight]
    have h3 : (3 : ℝ) ≤ ((Group.noncommutingGraph G).degree x : ℝ) := by
      exact_mod_cast Group.three_le_degree_noncommutingGraph x
    linarith
  exact unweighted_rhs_lp_sobolev_of_isoperimetry (isGraphWeight_noncommutingWeight G)
    (noncommutingIsoConst_pos hG) hv₀_pos hν_gt1 hp1 hp_lt hdeg_ge1
    (fun S hS ↦ isoperimetric_noncommutingGraph hG S
      (proper_subset_of_vertexMeasure_le_one_add hΩ hS)) f

/-- **Sharpness of $\Omega \ne \mathrm{univ}$ for $(\flat)$ on $\Gamma_{Q_8}$**: at
$\Omega = \mathrm{univ}$, the threshold $v_0 = 1 + \sum_{x \in \mathrm{univ}} \deg(x) = 25$
strictly exceeds the total vertex measure $24$, so for every $p \ge 1$ and every constant
$C \in \mathbb{R}$, the constant function $f \equiv 1$ violates $(\flat)$. -/
theorem not_noncommutingGraph_lp_sobolev_univ_q8 {p : ℝ} (hp1 : 1 ≤ p) (C : ℝ) :
    let Γ := Group.noncommutingGraph (QuaternionGroup 2)
    let b := noncommutingWeight (QuaternionGroup 2)
    let ν₂ := noncommutingRelIsoDimTwo (QuaternionGroup 2)
    let c := noncommutingIsoConst (QuaternionGroup 2)
    let v₀ := 1 + ∑ x : Group.Noncentral (QuaternionGroup 2), (Γ.degree x : ℝ)
    ¬ (∀ f : Group.Noncentral (QuaternionGroup 2) →₀ ℝ,
      c / (2 : ℝ) ^ (1 + 1 / ν₂ - 1 / p) *
          (∑ x ∈ f.support, |f x| ^ (ν₂ * p / (ν₂ - p))) ^ ((ν₂ - p) / (ν₂ * p)) ≤
        C * (∑' r : Group.Noncentral (QuaternionGroup 2) ×
                Group.Noncentral (QuaternionGroup 2),
              b r.1 r.2 * |f r.2 - f r.1| ^ p) ^ (1 / p) +
          c * paperSobolevCutoff b v₀ ν₂ f.support *
            (∑ x ∈ f.support, |f x| ^ p * WeightedGraph.weightedDegree b x) ^ (1 / p)) := by
  dsimp only
  intro hall
  let Γ := Group.noncommutingGraph (QuaternionGroup 2)
  let b := noncommutingWeight (QuaternionGroup 2)
  let ν₂ := noncommutingRelIsoDimTwo (QuaternionGroup 2)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hc_pos : 0 < noncommutingIsoConst (QuaternionGroup 2) :=
    noncommutingIsoConst_pos (Group.nonempty_noncentral_iff.mp ⟨q8I⟩)
  let v₀ := 1 + ∑ x : Group.Noncentral (QuaternionGroup 2), (Γ.degree x : ℝ)
  let f : Group.Noncentral (QuaternionGroup 2) →₀ ℝ :=
    Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hf_apply : ∀ x, f x = 1 := fun _ ↦ rfl
  have hf_supp : f.support = Finset.univ := by ext x; simp [hf_apply]
  have hspec := hall f
  have hμ_le_v₀ : WeightedGraph.vertexMeasure b f.support ≤ v₀ := by
    rw [hf_supp, vertexMeasure_noncommutingWeight]
    dsimp only [v₀]
    linarith
  have hgrad0 : (∑' r : Group.Noncentral (QuaternionGroup 2) ×
        Group.Noncentral (QuaternionGroup 2), b r.1 r.2 * |f r.2 - f r.1| ^ p) = 0 := by
    simp [hf_apply, Real.zero_rpow hp_pos.ne']
  have hlhs_sum : ∑ x ∈ f.support, |f x| ^ (ν₂ * p / (ν₂ - p)) = 6 := by
    rw [hf_supp, Finset.sum_congr rfl fun x _ ↦ by rw [hf_apply, abs_one, Real.one_rpow]]
    simp [QuaternionGroup.fintypeCard_noncentral_two]
  rw [hgrad0, Real.zero_rpow (one_div_ne_zero hp_pos.ne'), mul_zero, zero_add,
    paperSobolevCutoff_of_le hμ_le_v₀, mul_zero, zero_mul, hlhs_sum] at hspec
  exact not_lt_of_ge hspec (mul_pos (div_pos hc_pos (Real.rpow_pos_of_pos two_pos _))
    (Real.rpow_pos_of_pos (by norm_num) _))

end NoncommutingGraphSobolev

end Papers.arxiv_1502_01287
