module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc-Anh, "On the non-existence of
   limit E-Brody curves", arXiv:1507.02430 (v4), https://arxiv.org/abs/1507.02430. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import PaperLib.Analysis.Complex.MittagLeffler
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Infinite Real Products and Entire First-Order Jet Interpolation

This module formalizes the real infinite-product convergence criteria and the entire holomorphic
first-order jet interpolation construction from Section 2 of Tran Duc-Anh, *On the non-existence of
limit E-Brody curves* (`arXiv:1507.02430v4`), unconditionally under standard Lean axioms:

1. **Convergence of positive real infinite products**:
   For $c : \mathbb{N} \to \mathbb{R}$ with $c_n > 0$, we establish the equivalence between
   `Multipliable (fun n ↦ 1 + c n)`, `BddAbove` of the partial products
   $\prod_{n < N} (1 + c_n)$, `Summable c`, and the extended-real finiteness conditions
   $\sup_N \prod_{n < N} (1 + c_n) < \infty$ and $\sum_{n=0}^{\infty} c_n < \infty$ in
   $\mathbb{R}_{\ge 0}^\infty$ (guarding against totalized `tprod`/`tsum` junk values). When
   $0 < c_n < 1$ for all $n$, we prove unconditional convergence `Multipliable (fun n ↦ 1 - c n)`
   via antitone partial products and prove that $\prod_{n=0}^{\infty} (1 - c_n) > 0$ is equivalent
   to both `Summable c` and `Multipliable (fun n ↦ 1 + c n)`.
2. **Genus-$0$ double-zero entire product**:
   Given pairwise distinct nonzero nodes $\alpha : \mathbb{N} \to \mathbb{C}$ with
   $\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$, we show that $\mathrm{range}(\alpha)$ is closed
   and discrete in $\mathbb{C}$ and construct the canonical genus-$0$ entire function
   $h(z) = \prod_{j=0}^{\infty} (1 - z / \alpha_j)^2$ (`doubleZeroProd`), proving global complex
   differentiability, zero-set characterization $h(z) = 0 \iff z \in \mathrm{range}(\alpha)$,
   vanishing first derivatives $h'(\alpha_j) = 0$, and global nonvanishing-cofactor factorizations
   $h(z) = (z - \alpha_j)^2 u_j(z)$ with $u_j(\alpha_j) \neq 0$.
3. **Entire holomorphic first-order jet interpolation**:
   Combining the double-zero product $h$ with Mittag-Leffler realization of second-order principal
   parts (`Complex.exists_realizesPrincipalPartsOn`), we prove
   `exists_holomorphic_jet_interpolation`: for arbitrary target sequences
   $p, k : \mathbb{N} \to \mathbb{C}$, there exists an entire function
   $g : \mathbb{C} \to \mathbb{C}$ satisfying $g(\alpha_j) = p_j$ and $g'(\alpha_j) = k_j$ for
   every $j \in \mathbb{N}$, instantiated on $\alpha_j = (j + 1)^2$ (`quadNode`).

## Main declarations

* `Papers.arxiv_1507_02430.multipliable_one_add_iff_summable`,
  `Papers.arxiv_1507_02430.bddAbove_prod_one_add_iff_summable`,
  `Papers.arxiv_1507_02430.iSup_ennreal_prod_one_add_lt_top_iff_tsum_lt_top`:
  equivalence of convergence of $\prod (1 + c_n)$ and $\sum c_n$ for $c_n > 0$.
* `Papers.arxiv_1507_02430.multipliable_one_sub`,
  `Papers.arxiv_1507_02430.tprod_one_sub_pos_iff_summable`,
  `Papers.arxiv_1507_02430.tprod_one_sub_pos_iff_multipliable_one_add`,
  `Papers.arxiv_1507_02430.infinite_prod_one_add_and_one_sub_tfae`:
  unconditional multipliability of $\prod (1 - c_n)$ for $0 < c_n < 1$ and positivity equivalence.
* `Papers.arxiv_1507_02430.isClosed_range_of_summable_one_div_norm`,
  `Papers.arxiv_1507_02430.isDiscrete_range_of_summable_one_div_norm`:
  closedness and discreteness of $\mathrm{range}(\alpha)$ when $\sum |\alpha_j|^{-1} < \infty$.
* `Papers.arxiv_1507_02430.doubleZeroProd`,
  `Papers.arxiv_1507_02430.differentiable_doubleZeroProd`,
  `Papers.arxiv_1507_02430.doubleZeroProd_eq_zero_iff`,
  `Papers.arxiv_1507_02430.deriv_doubleZeroProd_eq_zero`,
  `Papers.arxiv_1507_02430.exists_doubleZeroProd_cofactor`:
  canonical double-zero entire product and local nonvanishing cofactor decomposition.
* `Papers.arxiv_1507_02430.exists_holomorphic_jet_interpolation`:
  entire first-order jet interpolation at sequences with $\sum |\alpha_j|^{-1} < \infty$.
* `Papers.arxiv_1507_02430.quadNode`,
  `Papers.arxiv_1507_02430.exists_holomorphic_jet_interpolation_quadNode`:
  concrete quadratic node sequence $(j + 1)^2$ and non-vacuity check.

## Source correspondence

In `main.tex` (`arXiv:1507.02430v4`, Section 2):

* Lemma 8 (lines 117–125):
  `multipliable_one_add_iff_summable`, `bddAbove_prod_one_add_iff_summable`,
  `iSup_ennreal_prod_one_add_lt_top_iff_summable`,
  `iSup_ennreal_prod_one_add_lt_top_iff_multipliable_one_add`,
  `tsum_ennreal_lt_top_iff_summable`, `tsum_ennreal_lt_top_iff_multipliable_one_add`,
  `iSup_ennreal_prod_one_add_lt_top_iff_tsum_lt_top`, `multipliable_one_sub`,
  `tprod_one_sub_pos_iff_summable`, `tprod_one_sub_pos_iff_multipliable_one_add`,
  `infinite_prod_one_add_and_one_sub_tfae`.
* Lemma 9 (lines 129–140):
  `doubleZeroProd`, `differentiable_doubleZeroProd`, `doubleZeroProd_eq_zero_iff`,
  `deriv_doubleZeroProd_eq_zero`, `exists_doubleZeroProd_cofactor`,
  `exists_holomorphic_jet_interpolation`.
-/

public section

open Bornology Filter Function Metric Polynomial Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1507_02430

/-! ### Positive Real Infinite Products and Summability -/

section RealInfiniteProducts

private lemma one_add_sum_le_prod_one_add {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (s : Finset ℕ) :
    1 + ∑ n ∈ s, c n ≤ ∏ n ∈ s, (1 + c n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hca : 0 ≤ c a := hc a
    have hsum : 0 ≤ ∑ n ∈ t, c n := Finset.sum_nonneg fun n _ ↦ hc n
    have hmul : (1 + c a) * (1 + ∑ n ∈ t, c n) ≤ (1 + c a) * ∏ n ∈ t, (1 + c n) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    linarith [mul_nonneg hca hsum]

private lemma bddAbove_prod_one_add_of_multipliable {c : ℕ → ℝ}
    (hm : Multipliable (fun n ↦ 1 + c n)) :
    BddAbove (Set.range fun N ↦ ∏ n ∈ Finset.range N, (1 + c n)) :=
  (hm.hasProd.comp tendsto_finset_range).bddAbove_range

private lemma summable_of_bddAbove_prod_one_add {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hbdd : BddAbove (Set.range fun N ↦ ∏ n ∈ Finset.range N, (1 + c n))) :
    Summable c := by
  obtain ⟨M, hM⟩ := hbdd
  refine summable_of_sum_range_le (c := M) hc fun N ↦ ?_
  have hle : 1 + ∑ n ∈ Finset.range N, c n ≤ ∏ n ∈ Finset.range N, (1 + c n) :=
    one_add_sum_le_prod_one_add hc (Finset.range N)
  linarith [hM ⟨N, rfl⟩]

/-- For a sequence $c : \mathbb{N} \to \mathbb{R}$ with $c_n > 0$, the infinite product
$\prod_{n=0}^{\infty} (1 + c_n)$ converges (`Multipliable`) if and only if $\sum_{n=0}^{\infty} c_n$
converges (`Summable`). -/
theorem multipliable_one_add_iff_summable {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) :
    Multipliable (fun n ↦ 1 + c n) ↔ Summable c :=
  ⟨fun hm ↦ summable_of_bddAbove_prod_one_add (fun n ↦ (hc n).le)
      (bddAbove_prod_one_add_of_multipliable hm),
    Real.multipliable_one_add_of_summable⟩

/-- For a sequence $c : \mathbb{N} \to \mathbb{R}$ with $c_n > 0$, the partial products
$N \mapsto \prod_{n < N} (1 + c_n)$ are bounded above if and only if $c$ is summable. -/
theorem bddAbove_prod_one_add_iff_summable {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) :
    BddAbove (Set.range fun N ↦ ∏ n ∈ Finset.range N, (1 + c n)) ↔ Summable c :=
  ⟨summable_of_bddAbove_prod_one_add fun n ↦ (hc n).le,
    fun hs ↦ bddAbove_prod_one_add_of_multipliable (Real.multipliable_one_add_of_summable hs)⟩

/-- For $c_n > 0$, the supremum of partial products in $\mathbb{R}_{\ge 0}^\infty$ is finite if and
only if $c$ is summable. -/
theorem iSup_ennreal_prod_one_add_lt_top_iff_summable {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) :
    (⨆ N : ℕ, ENNReal.ofReal (∏ n ∈ Finset.range N, (1 + c n))) < ⊤ ↔ Summable c := by
  rw [← bddAbove_prod_one_add_iff_summable hc]
  constructor
  · intro hlt
    refine ⟨(⨆ N : ℕ, ENNReal.ofReal (∏ n ∈ Finset.range N, (1 + c n))).toReal, ?_⟩
    rintro _ ⟨N, rfl⟩
    dsimp only
    have hpos : 0 ≤ ∏ n ∈ Finset.range N, (1 + c n) :=
      Finset.prod_nonneg fun n _ ↦ by linarith [hc n]
    rw [← ENNReal.toReal_ofReal hpos]
    exact ENNReal.toReal_mono hlt.ne
      (le_iSup (fun M : ℕ ↦ ENNReal.ofReal (∏ n ∈ Finset.range M, (1 + c n))) N)
  · rintro ⟨M, hM⟩
    have hle : (⨆ N : ℕ, ENNReal.ofReal (∏ n ∈ Finset.range N, (1 + c n))) ≤ ENNReal.ofReal M :=
      iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hM ⟨N, rfl⟩)
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- For $c_n > 0$, the supremum of partial products in $\mathbb{R}_{\ge 0}^\infty$ is finite if and
only if `fun n ↦ 1 + c n` is multipliable. -/
theorem iSup_ennreal_prod_one_add_lt_top_iff_multipliable_one_add {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) :
    (⨆ N : ℕ, ENNReal.ofReal (∏ n ∈ Finset.range N, (1 + c n))) < ⊤ ↔
      Multipliable (fun n ↦ 1 + c n) :=
  (iSup_ennreal_prod_one_add_lt_top_iff_summable hc).trans
    (multipliable_one_add_iff_summable hc).symm

/-- For $c_n > 0$, the extended-real series $\sum_{n=0}^{\infty} \mathrm{ofReal}(c_n)$ in
$\mathbb{R}_{\ge 0}^\infty$ is finite if and only if $c$ is summable in $\mathbb{R}$. -/
theorem tsum_ennreal_lt_top_iff_summable {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) :
    (∑' n : ℕ, ENNReal.ofReal (c n)) < ⊤ ↔ Summable c := by
  have hcoe : (fun n : ℕ ↦ ENNReal.ofReal (c n)) = fun n ↦ ((Real.toNNReal (c n) : ℝ≥0) : ℝ≥0∞) :=
    rfl
  have hreal : c = fun n : ℕ ↦ ((Real.toNNReal (c n) : ℝ≥0) : ℝ) :=
    funext fun n ↦ (Real.coe_toNNReal (c n) (hc n).le).symm
  rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
  conv_rhs => rw [hreal]
  exact NNReal.summable_coe.symm

/-- For $c_n > 0$, the extended-real series $\sum_{n=0}^{\infty} \mathrm{ofReal}(c_n)$ is finite if
and only if `fun n ↦ 1 + c n` is multipliable. -/
theorem tsum_ennreal_lt_top_iff_multipliable_one_add {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) :
    (∑' n : ℕ, ENNReal.ofReal (c n)) < ⊤ ↔ Multipliable (fun n ↦ 1 + c n) :=
  (tsum_ennreal_lt_top_iff_summable hc).trans (multipliable_one_add_iff_summable hc).symm

/-- Extended-real formulation of the positive infinite-product criterion: for $c_n > 0$,
$\sup_N \prod_{n < N} (1 + c_n) < \infty$ holds in $\mathbb{R}_{\ge 0}^\infty$ if and only if
$\sum_{n=0}^{\infty} c_n < \infty$. -/
theorem iSup_ennreal_prod_one_add_lt_top_iff_tsum_lt_top {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) :
    (⨆ N : ℕ, ENNReal.ofReal (∏ n ∈ Finset.range N, (1 + c n))) < ⊤ ↔
      (∑' n : ℕ, ENNReal.ofReal (c n)) < ⊤ :=
  (iSup_ennreal_prod_one_add_lt_top_iff_summable hc).trans
    (tsum_ennreal_lt_top_iff_summable hc).symm

private lemma prod_le_prod_nonneg {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n)
    (s : Finset ℕ) : ∏ n ∈ s, f n ≤ ∏ n ∈ s, g n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun n _ ↦ hf n) ((hf a).trans (hfg a))

private lemma hasProd_one_sub_ciInf {c : ℕ → ℝ} (hc₀ : ∀ n, 0 < c n) (hc₁ : ∀ n, c n < 1) :
    HasProd (fun n ↦ 1 - c n) (⨅ s : Finset ℕ, ∏ n ∈ s, (1 - c n)) := by
  have hanti : Antitone (fun s : Finset ℕ ↦ ∏ n ∈ s, (1 - c n)) := by
    intro s t hst
    dsimp only
    classical
    rw [← Finset.prod_sdiff hst]
    have hpos_s : 0 ≤ ∏ n ∈ s, (1 - c n) :=
      Finset.prod_nonneg fun n _ ↦ sub_nonneg.mpr (hc₁ n).le
    have hle_one : ∏ n ∈ t \ s, (1 - c n) ≤ 1 :=
      (prod_le_prod_nonneg (fun n ↦ sub_nonneg.mpr (hc₁ n).le)
        (fun n ↦ by linarith [hc₀ n]) (t \ s)).trans_eq Finset.prod_const_one
    nlinarith
  have hbdd : BddBelow (Set.range fun s : Finset ℕ ↦ ∏ n ∈ s, (1 - c n)) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun n _ ↦ sub_nonneg.mpr (hc₁ n).le⟩
  exact tendsto_atTop_ciInf hanti hbdd

/-- Whenever $0 < c_n < 1$ for every $n \in \mathbb{N}$, the infinite product
$\prod_{n=0}^{\infty} (1 - c_n)$ converges unconditionally (`Multipliable`) to the infimum of its
finite partial products, so `∏' n, (1 - c n)` never takes a totalized fallback value. -/
theorem multipliable_one_sub {c : ℕ → ℝ} (hc₀ : ∀ n, 0 < c n) (hc₁ : ∀ n, c n < 1) :
    Multipliable (fun n ↦ 1 - c n) :=
  ⟨_, hasProd_one_sub_ciInf hc₀ hc₁⟩

/-- Whenever $0 < c_n < 1$ for every $n \in \mathbb{N}$, the infinite product
$\prod_{n=0}^{\infty} (1 - c_n)$ is strictly positive if and only if $\sum_{n=0}^{\infty} c_n$
converges (`Summable c`). -/
theorem tprod_one_sub_pos_iff_summable {c : ℕ → ℝ} (hc₀ : ∀ n, 0 < c n) (hc₁ : ∀ n, c n < 1) :
    0 < (∏' n, (1 - c n)) ↔ Summable c := by
  constructor
  · intro hpos
    have hprod_eq : (∏' n, (1 - c n)) = ⨅ s : Finset ℕ, ∏ n ∈ s, (1 - c n) :=
      (hasProd_one_sub_ciInf hc₀ hc₁).tprod_eq
    have hbdd : BddBelow (Set.range fun s : Finset ℕ ↦ ∏ n ∈ s, (1 - c n)) :=
      ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun n _ ↦ sub_nonneg.mpr (hc₁ n).le⟩
    refine summable_of_sum_range_le (c := -Real.log (∏' n, (1 - c n)))
      (fun n ↦ (hc₀ n).le) fun N ↦ ?_
    have hle_prod : (∏' n, (1 - c n)) ≤ ∏ n ∈ Finset.range N, (1 - c n) :=
      hprod_eq ▸ ciInf_le hbdd (Finset.range N)
    have hprod_exp :
        ∏ n ∈ Finset.range N, (1 - c n) ≤ Real.exp (-∑ n ∈ Finset.range N, c n) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod_nonneg (fun n ↦ sub_nonneg.mpr (hc₁ n).le)
        (fun n ↦ by linarith [Real.add_one_le_exp (-c n)]) (Finset.range N)
    have hlog := Real.log_le_log hpos (hle_prod.trans hprod_exp)
    rw [Real.log_exp] at hlog
    linarith
  · intro hs
    have hlog : Summable (fun n ↦ Real.log (1 - c n)) := by
      simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
    rw [← Real.rexp_tsum_eq_tprod (fun n ↦ sub_pos.mpr (hc₁ n)) hlog]
    exact Real.exp_pos _

/-- Whenever $0 < c_n < 1$ for every $n \in \mathbb{N}$, $\prod_{n=0}^{\infty} (1 - c_n) > 0$ holds
if and only if $\prod_{n=0}^{\infty} (1 + c_n)$ converges (`Multipliable`). -/
theorem tprod_one_sub_pos_iff_multipliable_one_add {c : ℕ → ℝ}
    (hc₀ : ∀ n, 0 < c n) (hc₁ : ∀ n, c n < 1) :
    0 < (∏' n, (1 - c n)) ↔ Multipliable (fun n ↦ 1 + c n) :=
  (tprod_one_sub_pos_iff_summable hc₀ hc₁).trans (multipliable_one_add_iff_summable hc₀).symm

/-- Three-way equivalence for sequences $c : \mathbb{N} \to \mathbb{R}$ satisfying $0 < c_n < 1$:
convergence of $\prod_{n=0}^{\infty} (1 + c_n)$, summability of $\sum_{n=0}^{\infty} c_n$, and
strict positivity $\prod_{n=0}^{\infty} (1 - c_n) > 0$ are equivalent. -/
theorem infinite_prod_one_add_and_one_sub_tfae {c : ℕ → ℝ}
    (hc₀ : ∀ n, 0 < c n) (hc₁ : ∀ n, c n < 1) :
    List.TFAE [Multipliable (fun n ↦ 1 + c n), Summable c, 0 < ∏' n, (1 - c n)] := by
  tfae_have 1 ↔ 2 := multipliable_one_add_iff_summable hc₀
  tfae_have 3 ↔ 2 := tprod_one_sub_pos_iff_summable hc₀ hc₁
  tfae_finish

end RealInfiniteProducts

/-! ### Closedness and Discreteness of Summable-Reciprocal Node Sets -/

section DiscreteNodes

/-- If $\alpha : \mathbb{N} \to \mathbb{C}$ consists of nonzero complex numbers with
$\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$, then $\mathrm{range}(\alpha) \cap K$ is finite for
every compact subset $K \subseteq \mathbb{C}$. -/
theorem finite_range_inter_isCompact {α : ℕ → ℂ} (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) {K : Set ℂ} (hK : IsCompact K) :
    (Set.range α ∩ K).Finite := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hev : ∀ᶠ j in cofinite, 1 / ‖α j‖ < 1 / M :=
    hα_sum.tendsto_cofinite_zero.eventually (gt_mem_nhds (one_div_pos.mpr hM_pos))
  have hfin_idx : {j : ℕ | ¬ 1 / ‖α j‖ < 1 / M}.Finite := hev
  refine (hfin_idx.image α).subset ?_
  rintro z ⟨⟨j, rfl⟩, hjK⟩
  refine ⟨j, fun hlt ↦ ?_, rfl⟩
  have hnorm_pos : 0 < ‖α j‖ := norm_pos_iff.mpr (hα_ne j)
  have hnorm_le : ‖α j‖ ≤ M := (hR (α j) hjK).trans (le_max_left R 1)
  exact not_le_of_gt hlt (one_div_le_one_div_of_le hnorm_pos hnorm_le)

private lemma isClosed_univ_preimage_and_isDiscrete_range {α : ℕ → ℂ} (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) :
    IsClosed ((Subtype.val : ↥(Set.univ : Set ℂ) → ℂ) ⁻¹' Set.range α) ∧
      IsDiscrete (Set.range α) :=
  (Complex.isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite
    isOpen_univ (Set.subset_univ _)).mpr fun _ _ hK ↦
      finite_range_inter_isCompact hα_ne hα_sum hK

/-- If $\alpha : \mathbb{N} \to \mathbb{C}$ consists of nonzero complex numbers with
$\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$, then $\mathrm{range}(\alpha)$ is closed in
$\mathbb{C}$. -/
theorem isClosed_range_of_summable_one_div_norm {α : ℕ → ℂ} (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) :
    IsClosed (Set.range α) := by
  obtain ⟨C, hC_closed, hC_eq⟩ := isClosed_induced_iff.mp
    (isClosed_univ_preimage_and_isDiscrete_range hα_ne hα_sum).1
  have hEq : Set.range α = C := by
    ext z
    exact (by simpa using Set.ext_iff.mp hC_eq ⟨z, trivial⟩ : z ∈ C ↔ z ∈ Set.range α).symm
  exact hEq ▸ hC_closed

/-- If $\alpha : \mathbb{N} \to \mathbb{C}$ consists of nonzero complex numbers with
$\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$, then $\mathrm{range}(\alpha)$ is a discrete subset
of $\mathbb{C}$. -/
theorem isDiscrete_range_of_summable_one_div_norm {α : ℕ → ℂ} (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) :
    IsDiscrete (Set.range α) :=
  (isClosed_univ_preimage_and_isDiscrete_range hα_ne hα_sum).2

end DiscreteNodes

/-! ### Canonical Genus-$0$ Double-Zero Infinite Product -/

section DoubleZeroProduct

/-- The canonical genus-$0$ double-zero infinite product
$z \mapsto \prod_{j=0}^{\infty} (1 - z / \alpha_j)^2$ associated to a sequence
$\alpha : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def doubleZeroProd (α : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - z / α j) ^ 2

/-- Pointwise evaluation formula for `doubleZeroProd`. -/
@[simp, grind =]
theorem doubleZeroProd_apply (α : ℕ → ℂ) (z : ℂ) :
    doubleZeroProd α z = ∏' j : ℕ, (1 - z / α j) ^ 2 := by rw [doubleZeroProd]

/-- Definitional characterization of `doubleZeroProd` as a function $\mathbb{C} \to \mathbb{C}$. -/
theorem doubleZeroProd_def (α : ℕ → ℂ) :
    doubleZeroProd α = fun z ↦ ∏' j : ℕ, (1 - z / α j) ^ 2 :=
  funext (doubleZeroProd_apply α)

/-- At the origin, `doubleZeroProd α 0 = 1`. -/
theorem doubleZeroProd_zero (α : ℕ → ℂ) : doubleZeroProd α 0 = 1 := by simp

private noncomputable def doubleZeroTerm (α : ℕ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  -2 * (z / α j) + (z / α j) ^ 2

private lemma one_add_doubleZeroTerm (α : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    1 + doubleZeroTerm α j z = (1 - z / α j) ^ 2 := by dsimp [doubleZeroTerm]; ring

private lemma summable_sq_one_div_norm {α : ℕ → ℂ} (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) :
    Summable (fun j ↦ (1 / ‖α j‖) ^ 2) := by
  refine hα_sum.of_norm_bounded_eventually ?_
  filter_upwards [hα_sum.tendsto_cofinite_zero.eventually_le_const zero_lt_one] with j hj
  have h0 : 0 ≤ 1 / ‖α j‖ := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]; nlinarith

private lemma norm_doubleZeroTerm_le (α : ℕ → ℂ) (j : ℕ) {z : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖doubleZeroTerm α j z‖ ≤ 2 * R * (1 / ‖α j‖) + R ^ 2 * (1 / ‖α j‖) ^ 2 := by
  dsimp [doubleZeroTerm]
  have h1 : ‖-2 * (z / α j) + (z / α j) ^ 2‖ ≤ ‖-2 * (z / α j)‖ + ‖(z / α j) ^ 2‖ :=
    norm_add_le _ _
  have h2 : ‖-2 * (z / α j)‖ = 2 * (‖z‖ * (1 / ‖α j‖)) := by
    rw [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]; ring
  have h3 : ‖(z / α j) ^ 2‖ = ‖z‖ ^ 2 * (1 / ‖α j‖) ^ 2 := by rw [norm_pow, norm_div]; ring
  have h4 : 2 * (‖z‖ * (1 / ‖α j‖)) ≤ 2 * R * (1 / ‖α j‖) := by
    have : 0 ≤ 1 / ‖α j‖ := by positivity
    nlinarith
  have h5 : ‖z‖ ^ 2 * (1 / ‖α j‖) ^ 2 ≤ R ^ 2 * (1 / ‖α j‖) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg z), abs_of_nonneg hR])) (sq_nonneg _)
  linarith

private lemma summable_norm_doubleZeroTerm {α : ℕ → ℂ}
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (z : ℂ) :
    Summable (fun j ↦ ‖doubleZeroTerm α j z‖) :=
  ((hα_sum.mul_left (2 * ‖z‖)).add
    ((summable_sq_one_div_norm hα_sum).mul_left (‖z‖ ^ 2))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ norm_doubleZeroTerm_le α j (norm_nonneg z) le_rfl

/-- On every open ball centered at the origin, the factors $z \mapsto (1 - z / \alpha_j)^2$ have
locally uniformly convergent infinite product `doubleZeroProd α`. -/
theorem hasProdLocallyUniformlyOn_doubleZeroProd_ball {α : ℕ → ℂ}
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) {R : ℝ} (hR : 0 < R) :
    HasProdLocallyUniformlyOn (fun j z ↦ (1 - z / α j) ^ 2) (doubleZeroProd α)
      (Metric.ball 0 R) := by
  have hu : Summable (fun j ↦ 2 * R * (1 / ‖α j‖) + R ^ 2 * (1 / ‖α j‖) ^ 2) :=
    (hα_sum.mul_left (2 * R)).add ((summable_sq_one_div_norm hα_sum).mul_left (R ^ 2))
  have hbd : ∀ᶠ j in atTop, ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖doubleZeroTerm α j z‖ ≤ 2 * R * (1 / ‖α j‖) + R ^ 2 * (1 / ‖α j‖) ^ 2 :=
    Eventually.of_forall fun j z hz ↦
      norm_doubleZeroTerm_le α j hR.le (mem_ball_zero_iff.mp hz).le
  have hcts : ∀ j, ContinuousOn (fun z ↦ doubleZeroTerm α j z) (Metric.ball 0 R) := fun j ↦ by
    dsimp only [doubleZeroTerm]; fun_prop
  simpa only [one_add_doubleZeroTerm, doubleZeroProd_def] using
    Summable.hasProdLocallyUniformlyOn_nat_one_add isOpen_ball hu hbd hcts

/-- When $\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$, the canonical double-zero product
`doubleZeroProd α` is entire (`Differentiable ℂ (doubleZeroProd α)`). -/
theorem differentiable_doubleZeroProd {α : ℕ → ℂ}
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) :
    Differentiable ℂ (doubleZeroProd α) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hlim : TendstoLocallyUniformlyOn (fun (s : Finset ℕ) w ↦ ∏ j ∈ s, (1 - w / α j) ^ 2)
      (doubleZeroProd α) atTop (Metric.ball 0 R) :=
    hasProdLocallyUniformlyOn_doubleZeroProd_ball hα_sum (by positivity)
  have hdiff_fin : ∀ s : Finset ℕ,
      DifferentiableOn ℂ (fun w ↦ ∏ j ∈ s, (1 - w / α j) ^ 2) (Metric.ball 0 R) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | insert a t ha ih =>
      have hfac : DifferentiableOn ℂ (fun w ↦ (1 - w / α a) ^ 2) (Metric.ball 0 R) := by fun_prop
      simpa only [Finset.prod_insert ha] using hfac.fun_mul ih
  exact (hlim.differentiableOn (Eventually.of_forall hdiff_fin) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one ‖z‖)))

private def skipNatEquiv (j : ℕ) : ℕ ≃ {i : ℕ // i ≠ j} where
  toFun k := ⟨if k < j then k else k + 1, by split_ifs <;> omega⟩
  invFun i := if i.1 < j then i.1 else i.1 - 1
  left_inv k := by dsimp; split_ifs <;> omega
  right_inv := fun ⟨i, hi⟩ ↦ by ext; dsimp; split_ifs <;> omega

private lemma doubleZeroProd_split {α : ℕ → ℂ} (hα_sum : Summable (fun j ↦ 1 / ‖α j‖))
    (j : ℕ) (z : ℂ) :
    doubleZeroProd α z =
      (1 - z / α j) ^ 2 * ∏' i : {i : ℕ // i ≠ j}, (1 - z / α i) ^ 2 := by
  let f : ℕ → ℂ := fun i ↦ (1 - z / α i) ^ 2
  let S : Finset ℕ := {j}
  have ha : HasProd (f ∘ Subtype.val : ↥(S : Set ℕ) → ℂ) ((1 - z / α j) ^ 2) := by
    simpa only [S, f, Finset.prod_singleton] using S.hasProd f
  have hw_compl : Summable (fun x : ↥((S : Set ℕ)ᶜ) ↦ ‖doubleZeroTerm α x z‖) :=
    (summable_norm_doubleZeroTerm hα_sum z).subtype _
  have hm_compl : Multipliable (f ∘ Subtype.val : ↥((S : Set ℕ)ᶜ) → ℂ) := by
    simpa only [Function.comp_def, f, one_add_doubleZeroTerm] using
      multipliable_one_add_of_summable hw_compl
  rw [doubleZeroProd_apply, (ha.mul_compl hm_compl.hasProd).tprod_eq]
  exact congrArg (((1 - z / α j) ^ 2) * ·) (tprod_congr_subtype f fun i ↦ by simp [S])

/-- When $\alpha_j \neq 0$ for all $j$ and $\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$, the zeros
of `doubleZeroProd α` are precisely the points of $\mathrm{range}(\alpha)$. -/
theorem doubleZeroProd_eq_zero_iff {α : ℕ → ℂ} (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (z : ℂ) :
    doubleZeroProd α z = 0 ↔ z ∈ Set.range α := by
  constructor
  · intro hz
    by_contra hnot
    have hfac_ne : ∀ j, 1 + doubleZeroTerm α j z ≠ 0 := fun j ↦ by
      rw [one_add_doubleZeroTerm]
      refine pow_ne_zero 2 (sub_ne_zero.mpr fun h1 ↦ hnot ⟨j, ?_⟩)
      exact ((div_eq_one_iff_eq (hα_ne j)).mp h1.symm).symm
    have hne := tprod_one_add_ne_zero_of_summable hfac_ne (summable_norm_doubleZeroTerm hα_sum z)
    simp only [one_add_doubleZeroTerm, ← doubleZeroProd_apply] at hne
    exact hne hz
  · rintro ⟨j, rfl⟩
    rw [doubleZeroProd_split hα_sum j (α j), div_self (hα_ne j)]; simp

/-- `doubleZeroProd α` is non-constant whenever $\alpha_j \neq 0$ for all $j$ and
$\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$. -/
theorem doubleZeroProd_ne_zero_of_zero_and_eq_zero_node {α : ℕ → ℂ}
    (hα_ne : ∀ j, α j ≠ 0) (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) :
    doubleZeroProd α (α 0) ≠ doubleZeroProd α 0 := by
  rw [(doubleZeroProd_eq_zero_iff hα_ne hα_sum (α 0)).mpr ⟨0, rfl⟩, doubleZeroProd_zero]
  exact zero_ne_one

private noncomputable def doubleZeroCofactor (α : ℕ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  (α j)⁻¹ ^ 2 * ∏' i : {i : ℕ // i ≠ j}, (1 - z / α i) ^ 2

private lemma doubleZeroCofactor_eq_doubleZeroProd_skip (α : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    doubleZeroCofactor α j z =
      (α j)⁻¹ ^ 2 * doubleZeroProd (fun k ↦ α (skipNatEquiv j k)) z :=
  congrArg ((α j)⁻¹ ^ 2 * ·)
    ((skipNatEquiv j).tprod_eq fun i : {i : ℕ // i ≠ j} ↦ (1 - z / α i) ^ 2).symm

private lemma differentiable_doubleZeroCofactor {α : ℕ → ℂ}
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (j : ℕ) :
    Differentiable ℂ (doubleZeroCofactor α j) := by
  have hsum_skip : Summable (fun k ↦ 1 / ‖α (skipNatEquiv j k)‖) :=
    hα_sum.comp_injective (Subtype.val_injective.comp (skipNatEquiv j).injective)
  rw [funext (doubleZeroCofactor_eq_doubleZeroProd_skip α j)]
  exact (differentiable_doubleZeroProd hsum_skip).const_mul ((α j)⁻¹ ^ 2)

private lemma doubleZeroCofactor_ne_zero {α : ℕ → ℂ} (hα_inj : Function.Injective α)
    (hα_ne : ∀ j, α j ≠ 0) (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (j : ℕ) :
    doubleZeroCofactor α j (α j) ≠ 0 := by
  rw [doubleZeroCofactor_eq_doubleZeroProd_skip]
  refine mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hα_ne j))) ?_
  have hsum_skip : Summable (fun k ↦ 1 / ‖α (skipNatEquiv j k)‖) :=
    hα_sum.comp_injective (Subtype.val_injective.comp (skipNatEquiv j).injective)
  rw [Ne, doubleZeroProd_eq_zero_iff (fun k ↦ hα_ne _) hsum_skip]
  exact fun ⟨k, hk⟩ ↦ (skipNatEquiv j k).2 (hα_inj hk)

private lemma doubleZeroProd_eq_sq_mul_cofactor {α : ℕ → ℂ} (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (j : ℕ) (z : ℂ) :
    doubleZeroProd α z = (z - α j) ^ 2 * doubleZeroCofactor α j z := by
  rw [doubleZeroProd_split hα_sum j z, doubleZeroCofactor]
  have hfac : (1 - z / α j) ^ 2 = (z - α j) ^ 2 * (α j)⁻¹ ^ 2 := by
    have hj := hα_ne j; field_simp [hj]; ring
  rw [hfac, mul_assoc]

/-- Global double-zero cofactor factorization: for each index $j \in \mathbb{N}$, there exists an
entire function $u : \mathbb{C} \to \mathbb{C}$ nonvanishing at $\alpha_j$ such that
$\mathrm{doubleZeroProd}(\alpha)(z) = (z - \alpha_j)^2 u(z)$ for every $z \in \mathbb{C}$. -/
theorem exists_doubleZeroProd_cofactor {α : ℕ → ℂ} (hα_inj : Function.Injective α)
    (hα_ne : ∀ j, α j ≠ 0) (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (j : ℕ) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ u (α j) ≠ 0 ∧
      ∀ z : ℂ, doubleZeroProd α z = (z - α j) ^ 2 * u z :=
  ⟨doubleZeroCofactor α j, differentiable_doubleZeroCofactor hα_sum j,
    doubleZeroCofactor_ne_zero hα_inj hα_ne hα_sum j,
    doubleZeroProd_eq_sq_mul_cofactor hα_ne hα_sum j⟩

/-- The derivative of `doubleZeroProd α` vanishes at every node $\alpha_j$. -/
theorem deriv_doubleZeroProd_eq_zero {α : ℕ → ℂ} (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (j : ℕ) :
    deriv (doubleZeroProd α) (α j) = 0 := by
  rw [funext (doubleZeroProd_eq_sq_mul_cofactor hα_ne hα_sum j)]
  have h1 : HasDerivAt (fun z : ℂ ↦ (z - α j) ^ 2)
      ((2 : ℕ) * (α j - α j) ^ (2 - 1) * 1) (α j) :=
    ((hasDerivAt_id (α j)).sub_const (α j)).fun_pow 2
  have h2 := (differentiable_doubleZeroCofactor hα_sum j (α j)).hasDerivAt
  simpa using (h1.fun_mul h2).deriv

end DoubleZeroProduct

/-! ### Entire Holomorphic First-Order Jet Interpolation -/

section JetInterpolation

/-- **Entire holomorphic first-order jet interpolation**: let $\{\alpha_j\}_{j=0}^{\infty}$ be a
sequence of pairwise distinct nonzero complex numbers satisfying
$\sum_{j=0}^{\infty} |\alpha_j|^{-1} < \infty$. Then for arbitrary complex sequences $p$ and $k$,
there exists an entire holomorphic function $g : \mathbb{C} \to \mathbb{C}$ satisfying
$g(\alpha_j) = p_j$ and $g'(\alpha_j) = k_j$ for every $j \in \mathbb{N}$. -/
theorem exists_holomorphic_jet_interpolation {α : ℕ → ℂ}
    (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    (hα_sum : Summable (fun j ↦ 1 / ‖α j‖)) (p k : ℕ → ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ j : ℕ, g (α j) = p j ∧ deriv g (α j) = k j := by
  classical
  let h : ℂ → ℂ := doubleZeroProd α
  let u : ℕ → ℂ → ℂ := doubleZeroCofactor α
  let c₀ : ℕ → ℂ := fun j ↦ (u j (α j))⁻¹
  let c₁ : ℕ → ℂ := fun j ↦ -deriv (u j) (α j) * (u j (α j))⁻¹ ^ 2
  let A : ℕ → ℂ := fun j ↦ p j * c₀ j
  let B : ℕ → ℂ := fun j ↦ p j * c₁ j + k j * c₀ j
  let Q : ℂ → ℂ[X] := fun s ↦
    if hs : s ∈ Set.range α then
      Polynomial.C (B hs.choose) * Polynomial.X +
        Polynomial.C (A hs.choose) * Polynomial.X ^ 2
    else 0
  have ⟨hclosed_univ, hdisc⟩ := isClosed_univ_preimage_and_isDiscrete_range hα_ne hα_sum
  obtain ⟨M, hM_real, _⟩ :=
    Complex.exists_realizesPrincipalPartsOn isOpen_univ (Set.subset_univ _) hclosed_univ hdisc Q
  obtain ⟨hM_diff, hM_poles⟩ := Complex.realizesPrincipalPartsOn_iff.mp hM_real
  let g : ℂ → ℂ := fun z ↦ if hz : z ∈ Set.range α then p hz.choose else h z * M z
  have hg_val : ∀ j : ℕ, g (α j) = p j := fun j ↦ by
    dsimp only [g]; split_ifs with hz
    · exact congrArg p (hα_inj hz.choose_spec)
    · exact False.elim (hz ⟨j, rfl⟩)
  have hQ_eval : ∀ (j : ℕ) (z : ℂ),
      Complex.principalPartFun (α j) (Q (α j)) z =
        B j * (z - α j)⁻¹ + A j * ((z - α j)⁻¹) ^ 2 := fun j z ↦ by
    rw [Complex.principalPartFun_apply]; dsimp only [Q]; split_ifs with hs
    · rw [hα_inj hs.choose_spec]; simp
    · exact False.elim (hs ⟨j, rfl⟩)
  have hg_hasDeriv : ∀ j : ℕ, HasDerivAt g (k j) (α j) := by
    intro j
    obtain ⟨V₀, hV₀_open, hαV₀, _, η, hη_diff, hM_eq⟩ := hM_poles (α j) ⟨j, rfl⟩
    obtain ⟨W, hW_open, hW_inter⟩ :=
      isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc (α j) ⟨j, rfl⟩
    let V : Set ℂ := V₀ ∩ W
    have hV_open : IsOpen V := hV₀_open.inter hW_open
    have hαV : α j ∈ V := ⟨hαV₀, ((Set.ext_iff.mp hW_inter (α j)).mpr rfl).1⟩
    let G : ℂ → ℂ := fun w ↦ u j w * (A j + B j * (w - α j) + (w - α j) ^ 2 * η w)
    have hu_ne : u j (α j) ≠ 0 := doubleZeroCofactor_ne_zero hα_inj hα_ne hα_sum j
    have hgG : g =ᶠ[𝓝 (α j)] G := by
      filter_upwards [hV_open.mem_nhds hαV] with w hw
      rcases eq_or_ne w (α j) with rfl | hw_ne
      · rw [hg_val j]; dsimp only [G, A, c₀]
        simp only [sub_self, mul_zero, add_zero, zero_pow two_ne_zero, zero_mul]
        field_simp [hu_ne]
      · have hw_not_range : w ∉ Set.range α := fun hwS ↦ by
          have hw_mem : w ∈ W ∩ Set.range α := ⟨hw.2, hwS⟩
          rw [hW_inter, Set.mem_singleton_iff] at hw_mem
          exact hw_ne hw_mem
        have hw_g : g w = h w * M w :=
          dite_eq_right_iff.mpr fun hz ↦ False.elim (hw_not_range hz)
        rw [hw_g]
        dsimp only [h]
        rw [doubleZeroProd_eq_sq_mul_cofactor hα_ne hα_sum j w,
          hM_eq w ⟨hw.1, hw_ne⟩, hQ_eval j w]
        dsimp only [G, u]
        have hd : w - α j ≠ 0 := sub_ne_zero.mpr hw_ne
        field_simp [hd]; ring
    have hη_at : DifferentiableAt ℂ η (α j) :=
      hη_diff.differentiableAt (hV₀_open.mem_nhds hαV₀)
    have hsq_deriv : HasDerivAt (fun w : ℂ ↦ (w - α j) ^ 2) 0 (α j) := by
      simpa using ((hasDerivAt_id (α j)).sub_const (α j)).fun_pow 2
    have hrem_deriv : HasDerivAt (fun w : ℂ ↦ (w - α j) ^ 2 * η w) 0 (α j) := by
      simpa using hsq_deriv.fun_mul hη_at.hasDerivAt
    have hlin_deriv : HasDerivAt (fun w : ℂ ↦ A j + B j * (w - α j)) (B j) (α j) := by
      simpa using (hasDerivAt_const (α j) (A j)).fun_add
        (((hasDerivAt_id (α j)).sub_const (α j)).const_mul (B j))
    have hinner_deriv :
        HasDerivAt (fun w : ℂ ↦ A j + B j * (w - α j) + (w - α j) ^ 2 * η w) (B j) (α j) := by
      simpa using hlin_deriv.fun_add hrem_deriv
    have hu_deriv : HasDerivAt (u j) (deriv (u j) (α j)) (α j) :=
      (differentiable_doubleZeroCofactor hα_sum j (α j)).hasDerivAt
    have hG_deriv : HasDerivAt G (k j) (α j) := by
      have hprod : HasDerivAt G
          (deriv (u j) (α j) *
              (A j + B j * (α j - α j) + (α j - α j) ^ 2 * η (α j)) +
            u j (α j) * B j) (α j) := hu_deriv.fun_mul hinner_deriv
      have hval :
          deriv (u j) (α j) *
              (A j + B j * (α j - α j) + (α j - α j) ^ 2 * η (α j)) +
            u j (α j) * B j = k j := by
        simp only [sub_self, mul_zero, add_zero, zero_pow two_ne_zero, zero_mul, A, B, c₀, c₁]
        field_simp [hu_ne]
        ring
      exact hval ▸ hprod
    exact hG_deriv.congr_of_eventuallyEq hgG
  have hg_diff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ Set.range α
    · rcases hz with ⟨j, rfl⟩
      exact (hg_hasDeriv j).differentiableAt
    · have hopen_compl : IsOpen (Set.range α)ᶜ :=
        (isClosed_range_of_summable_one_div_norm hα_ne hα_sum).isOpen_compl
      have hM_compl : DifferentiableOn ℂ M (Set.range α)ᶜ :=
        hM_diff.mono fun _ hw ↦ ⟨trivial, hw⟩
      have hM_at : DifferentiableAt ℂ M z :=
        hM_compl.differentiableAt (hopen_compl.mem_nhds hz)
      have hh_at : DifferentiableAt ℂ h z :=
        differentiable_doubleZeroProd hα_sum z
      have hprod_at : DifferentiableAt ℂ (fun w ↦ h w * M w) z := hh_at.fun_mul hM_at
      refine hprod_at.congr_of_eventuallyEq ?_
      filter_upwards [hopen_compl.mem_nhds hz] with w hw
      dsimp only [g]
      split_ifs with hwS
      · exact False.elim (hw hwS)
      · rfl
  exact ⟨g, hg_diff, fun j ↦ ⟨hg_val j, (hg_hasDeriv j).deriv⟩⟩

end JetInterpolation

/-! ### Canonical Benchmark Sequences and Non-Vacuity Witnesses -/

section BenchmarkExamples

/-- The canonical quadratic node sequence $j \mapsto (j + 1)^2$ in $\mathbb{C}$, forming a concrete
sequence of pairwise distinct nonzero nodes with summable reciprocal norms. -/
noncomputable def quadNode (j : ℕ) : ℂ :=
  ((j + 1 : ℕ) : ℂ) ^ 2

/-- Pointwise evaluation formula for `quadNode`. -/
@[simp, grind =]
theorem quadNode_apply (j : ℕ) :
    quadNode j = ((j + 1 : ℕ) : ℂ) ^ 2 := by
  rw [quadNode]

/-- Definitional characterization of `quadNode` as a sequence $\mathbb{N} \to \mathbb{C}$. -/
theorem quadNode_def :
    quadNode = fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) ^ 2 := by
  ext j
  exact quadNode_apply j

/-- The quadratic node sequence `quadNode` is injective. -/
theorem injective_quadNode : Function.Injective quadNode := by
  intro i j hij
  have hcast : (((i + 1) ^ 2 : ℕ) : ℂ) = (((j + 1) ^ 2 : ℕ) : ℂ) := by
    simpa [quadNode, Nat.cast_pow] using hij
  have hnat : (i + 1) ^ 2 = (j + 1) ^ 2 := Nat.cast_injective hcast
  have hsucc : i + 1 = j + 1 := Nat.pow_left_injective (by decide : 2 ≠ 0) hnat
  omega

/-- Every quadratic node `quadNode j` is nonzero. -/
theorem quadNode_ne_zero (j : ℕ) : quadNode j ≠ 0 :=
  pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))

/-- The reciprocal norms $j \mapsto |\mathrm{quadNode}(j)|^{-1} = (j + 1)^{-2}$ form a summable real
series. -/
theorem summable_one_div_norm_quadNode :
    Summable (fun j : ℕ ↦ 1 / ‖quadNode j‖) := by
  have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr hp
  refine hshift.congr fun j ↦ ?_
  rw [quadNode_apply, norm_pow, Complex.norm_natCast]

/-- Concrete non-vacuity check for entire first-order jet interpolation along `quadNode`: for any
prescribed values $p$ and derivatives $k$, there exists an entire function $g : \mathbb{C} \to
\mathbb{C}$ satisfying $g((j + 1)^2) = p_j$ and $g'((j + 1)^2) = k_j$ for all $j \in \mathbb{N}$. -/
theorem exists_holomorphic_jet_interpolation_quadNode (p k : ℕ → ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ j : ℕ, g (quadNode j) = p j ∧ deriv g (quadNode j) = k j :=
  exists_holomorphic_jet_interpolation injective_quadNode quadNode_ne_zero
    summable_one_div_norm_quadNode p k

/-- Concrete non-constant jet witness along `quadNode` prescribing $g((j + 1)^2) = j$ and
$g'((j + 1)^2) = j + 1$ simultaneously for every $j \in \mathbb{N}$. -/
theorem exists_nonconstant_jet_interpolant_quadNode :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g (quadNode 0) ≠ g (quadNode 1) ∧
      ∀ j : ℕ, g (quadNode j) = (j : ℂ) ∧ deriv g (quadNode j) = ((j + 1 : ℕ) : ℂ) := by
  obtain ⟨g, hg_diff, hg_jet⟩ :=
    exists_holomorphic_jet_interpolation_quadNode (fun j ↦ (j : ℂ)) (fun j ↦ ((j + 1 : ℕ) : ℂ))
  refine ⟨g, hg_diff, ?_, hg_jet⟩
  rw [(hg_jet 0).1, (hg_jet 1).1]
  norm_num

/-- Concrete positive witness for the infinite-product criterion on $c_n = (n + 2)^{-2} \in (0, 1)$:
both $\prod_{n=0}^{\infty} (1 + (n + 2)^{-2})$ and $\prod_{n=0}^{\infty} (1 - (n + 2)^{-2})$
converge with strictly positive $(1 - c_n)$-product. -/
theorem multipliable_and_tprod_pos_inv_shift_sq :
    Multipliable (fun n : ℕ ↦ 1 + 1 / ((n + 2 : ℕ) : ℝ) ^ 2) ∧
      Multipliable (fun n : ℕ ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) ∧
      0 < ∏' n : ℕ, (1 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
  have hc₀ : ∀ n : ℕ, 0 < 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := fun n ↦ by positivity
  have hc₁ : ∀ n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ 2 < 1 := by
    intro n
    have hgt : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      nlinarith
    exact (div_lt_one (by positivity)).mpr hgt
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) 2).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact ⟨(multipliable_one_add_iff_summable hc₀).mpr hsum,
    multipliable_one_sub hc₀ hc₁,
    (tprod_one_sub_pos_iff_summable hc₀ hc₁).mpr hsum⟩

/-- Concrete boundary/divergent witness on $c_n = (n + 2)^{-1} \in (0, 1)$: the harmonic product
$\prod_{n=0}^{\infty} (1 + (n + 2)^{-1})$ is not multipliable, while
$\prod_{n=0}^{\infty} (1 - (n + 2)^{-1})$ converges unconditionally to $0$. -/
theorem not_multipliable_one_add_and_tprod_one_sub_eq_zero_harmonic :
    ¬ Multipliable (fun n : ℕ ↦ 1 + 1 / ((n + 2 : ℕ) : ℝ)) ∧
      Multipliable (fun n : ℕ ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ)) ∧
      (∏' n : ℕ, (1 - 1 / ((n + 2 : ℕ) : ℝ))) = 0 := by
  have hc₀ : ∀ n : ℕ, 0 < 1 / ((n + 2 : ℕ) : ℝ) := fun n ↦ by positivity
  have hc₁ : ∀ n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
    intro n
    have hgt : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ (Nat.zero_lt_succ n)
    exact (div_lt_one (by positivity)).mpr hgt
  have hnsum : ¬ Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) :=
    mt (summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ)) 2).mp Real.not_summable_one_div_natCast
  have hm_sub : Multipliable (fun n : ℕ ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ)) :=
    multipliable_one_sub hc₀ hc₁
  have hnonneg : 0 ≤ ∏' n : ℕ, (1 - 1 / ((n + 2 : ℕ) : ℝ)) :=
    ge_of_tendsto' hm_sub.hasProd fun s ↦
      Finset.prod_nonneg fun n _ ↦ sub_nonneg.mpr (hc₁ n).le
  have hnot_pos : ¬ 0 < ∏' n : ℕ, (1 - 1 / ((n + 2 : ℕ) : ℝ)) :=
    mt (tprod_one_sub_pos_iff_summable hc₀ hc₁).mp hnsum
  exact ⟨mt (multipliable_one_add_iff_summable hc₀).mp hnsum,
    hm_sub, le_antisymm (not_lt.mp hnot_pos) hnonneg⟩

end BenchmarkExamples

end Papers.arxiv_1507_02430
