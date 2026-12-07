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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1507_00177.NisanWigdersonDerivatives

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.PiLex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1507_00177.BinomialEstimates

/-!
# Quantitative complexity-measure lower bound for Nisan--Wigderson polynomials

This module formalizes Section 5 and the quantitative core of Appendix A of Kumar and Saptharishi
(`arXiv:1507.00177v1`):
* Lemma A.7 (`nw_T2_bound`) and Lemma A.10 (`nw_T3_pair_bound`).
* Lemma 5.3: compiling counterexample showing `k = 0` fails the Goldilocks constraint
  `m^k ≥ (1 + ε)^(2(d - k))` (`lem_ks_tight_bound_k_zero_counterexample`), repaired parameter
  existence for `k = Θ(√d)` (`exists_goldilocksParams_of_k`), and the explicit lower bounds on
  $\Gamma^{\mathrm{PSD}}_{k,\ell}(\mathrm{NW}_{d,m,e})$ (`projectedShiftedPartials_nw_ge`) and
  $\mathrm{rank}(C_{k,\ell}(\mathrm{NW}_{d,m,e}))$ (`rank_coeffMatrix_nw_ge`).
* Lemmas 5.8 and 5.9 (`exists_subset_evalShiftedPartialMeasure_nw_ge`): combining the
  coefficient-matrix rank bound with `exists_subset_rank_evalMatrix_ge` and `rank_mul_ge` to
  lower bound $\mathrm{rank}(\Lambda(\mathrm{NW})) = \Gamma_{k,\ell,S}(\mathrm{NW})$.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset Real

section QuantitativeNW

variable {K E : Type*}

/-- Basic arithmetic inequalities following from `GoldilocksParams`. -/
private theorem goldilocks_n_bounds (p : GoldilocksParams) :
    let n := p.m * p.d
    16 ≤ n ∧ p.d ^ 3 ≤ n ∧ 8 * p.d ≤ n ∧ p.l ≤ n ∧ 4 * p.d ≤ p.l ∧ 4 * p.d ≤ n - p.l := by
  intro n
  have hd : 16 ≤ p.d := p.hd
  have hm : p.d ^ 2 ≤ p.m := p.hdm
  have hd3 : p.d ^ 3 ≤ n := by
    calc p.d ^ 3 = p.d ^ 2 * p.d := by ring
      _ ≤ p.m * p.d := Nat.mul_le_mul_right p.d hm
  have hn16 : 16 ≤ n := by
    have : 16 ^ 3 ≤ p.d ^ 3 := Nat.pow_le_pow_left hd 3
    omega
  have h8d : 8 * p.d ≤ n := by
    calc 8 * p.d ≤ p.d ^ 2 * p.d := Nat.mul_le_mul_right p.d (by nlinarith)
      _ ≤ n := hd3
  have hnR : (p.d : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hd3
  have hdR : (16 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast hd
  have h16d_le_d3 : (16 : ℝ) * (p.d : ℝ) ≤ (p.d : ℝ) ^ 3 := by
    have hd2 : (256 : ℝ) ≤ (p.d : ℝ) ^ 2 := by nlinarith
    have hcube : (p.d : ℝ) ^ 3 = (p.d : ℝ) * (p.d : ℝ) ^ 2 := by ring
    nlinarith
  have hl_ge : (n : ℝ) / 4 ≤ (p.l : ℝ) := by
    have h1 := p.hl_lo
    have h2 := p.heps_le
    have h3 : (4096 : ℝ) ≤ (n : ℝ) := by
      have : (16 : ℝ) ^ 3 ≤ (p.d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hdR 3
      linarith [show (16 : ℝ) ^ 3 = 4096 by norm_num]
    nlinarith
  have h4dl : 4 * p.d ≤ p.l := by
    have h1 : (4 * p.d : ℝ) ≤ (n : ℝ) / 4 := by linarith
    have h2 : (4 * p.d : ℝ) ≤ (p.l : ℝ) := h1.trans hl_ge
    exact_mod_cast h2
  have hln : p.l ≤ n := by
    have h1 := p.hl_hi
    have h2 := p.heps_pos
    have h3 : (4096 : ℝ) ≤ (n : ℝ) := by
      have : (16 : ℝ) ^ 3 ≤ (p.d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hdR 3
      linarith [show (16 : ℝ) ^ 3 = 4096 by norm_num]
    have h4 : (p.l : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h4
  have h4dnl : 4 * p.d ≤ n - p.l := by
    have h1 := p.hl_hi
    have h2 := p.heps_pos
    have h3 : (n : ℝ) / 4 ≤ ((n - p.l : ℕ) : ℝ) := by
      rw [Nat.cast_sub hln]
      have : (4096 : ℝ) ≤ (n : ℝ) := by
        have : (16 : ℝ) ^ 3 ≤ (p.d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hdR 3
        linarith [show (16 : ℝ) ^ 3 = 4096 by norm_num]
      nlinarith
    have h4 : (4 * p.d : ℝ) ≤ (n : ℝ) / 4 := by linarith
    have h5 : (4 * p.d : ℝ) ≤ ((n - p.l : ℕ) : ℝ) := h4.trans h3
    exact_mod_cast h5
  exact ⟨hn16, hd3, h8d, hln, h4dl, h4dnl⟩

/-- Uniform binomial ratio estimate under `GoldilocksParams` for `|a| ≤ 2d`, `|b| ≤ d`,
`|a - b| ≤ 2d`. -/
private theorem goldilocks_binom_bounds (p : GoldilocksParams) {a b : ℤ}
    (ha : a.natAbs ≤ 2 * p.d) (hb : b.natAbs ≤ p.d) (hab : (a - b).natAbs ≤ 2 * p.d) :
    let n := p.m * p.d
    let n' := ((n : ℤ) - a).toNat
    let l' := ((p.l : ℤ) - b).toNat
    let err : ℝ := 4 + 2 * (b.natAbs : ℝ) * p.eps ^ 2
    Real.exp (-err) * ((2 : ℝ) ^ (-a) * (1 + p.eps) ^ (a - 2 * b)) * ((n.choose p.l : ℕ) : ℝ) ≤
      ((n'.choose l' : ℕ) : ℝ) ∧
    ((n'.choose l' : ℕ) : ℝ) ≤
      Real.exp err * ((2 : ℝ) ^ (-a) * (1 + p.eps) ^ (a - 2 * b)) * ((n.choose p.l : ℕ) : ℝ) := by
  intro n n' l' err
  obtain ⟨hn16, hd3, h8d, hln, h4dl, h4dnl⟩ := goldilocks_n_bounds p
  have hba := binom_approx_explicit (n := n) (l := p.l) (a := a) (b := b) (ε := p.eps)
    hn16 p.heps_pos.le p.heps_le p.hl_lo p.hl_hi (by omega) (by omega) (by omega)
  have hchoose_pos : (0 : ℝ) < ((n.choose p.l : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hln)
  have herr_le : 2 * (a : ℝ) ^ 2 / (n : ℝ) + 2 * (b : ℝ) ^ 2 / (p.l : ℝ) +
      2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - p.l : ℕ) : ℝ) +
      2 * (b.natAbs : ℝ) * p.eps ^ 2 +
      4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ) ≤ err := by
    have hdR : (16 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast p.hd
    have hnR : (p.d : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hd3
    have hlR : (n : ℝ) / 4 ≤ (p.l : ℝ) := by
      have : (4096 : ℝ) ≤ (n : ℝ) := by nlinarith [pow_le_pow_left₀ (by norm_num) hdR 3]
      nlinarith [p.hl_lo, p.heps_le]
    have hnlR : (n : ℝ) / 4 ≤ ((n - p.l : ℕ) : ℝ) := by
      rw [Nat.cast_sub hln]
      have : (4096 : ℝ) ≤ (n : ℝ) := by nlinarith [pow_le_pow_left₀ (by norm_num) hdR 3]
      nlinarith [p.hl_hi, p.heps_pos]
    have haR : (a : ℝ) ^ 2 ≤ 4 * (p.d : ℝ) ^ 2 := by
      have h1 : |(a : ℝ)| ≤ 2 * (p.d : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast ha
      have hsq : |(a : ℝ)| ^ 2 ≤ (2 * (p.d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      linarith
    have hbR : (b : ℝ) ^ 2 ≤ (p.d : ℝ) ^ 2 := by
      have h1 : |(b : ℝ)| ≤ (p.d : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hb
      have hsq : |(b : ℝ)| ^ 2 ≤ (p.d : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at hsq
    have habR : ((a - b : ℤ) : ℝ) ^ 2 ≤ 4 * (p.d : ℝ) ^ 2 := by
      have h1 : |((a - b : ℤ) : ℝ)| ≤ 2 * (p.d : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hab
      have hsq : |((a - b : ℤ) : ℝ)| ^ 2 ≤ (2 * (p.d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      linarith
    have h16d2 : (16 : ℝ) * (p.d : ℝ) ^ 2 ≤ (p.d : ℝ) ^ 3 := by
      have hcube : (p.d : ℝ) ^ 3 = (p.d : ℝ) * (p.d : ℝ) ^ 2 := by ring
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hl_pos : (0 : ℝ) < (p.l : ℝ) := by linarith
    have hnl_pos : (0 : ℝ) < ((n - p.l : ℕ) : ℝ) := by linarith
    have h1 : 2 * (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]; nlinarith
    have h2 : 2 * (b : ℝ) ^ 2 / (p.l : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hl_pos]; nlinarith
    have h3 : 2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - p.l : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hnl_pos]; nlinarith
    have h4 : 4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have hb1 : (b.natAbs : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast hb
      have hab1 : ((a - b).natAbs : ℝ) ≤ 2 * (p.d : ℝ) := by exact_mod_cast hab
      have h12d : (12 : ℝ) * (p.d : ℝ) ≤ (p.d : ℝ) ^ 2 := by nlinarith
      nlinarith
    dsimp only [err]
    linarith
  have hideal_pos : 0 < (2 : ℝ) ^ (-a) * (1 + p.eps) ^ (a - 2 * b) := by
    have : (0 : ℝ) < 1 + p.eps := by linarith [p.heps_pos]
    positivity
  constructor
  · have hlow := (le_div_iff₀ hchoose_pos).mp hba.1
    refine le_trans ?_ hlow
    refine mul_le_mul_of_nonneg_right ?_ hchoose_pos.le
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hideal_pos.le
  · have hhi := (div_le_iff₀ hchoose_pos).mp hba.2
    refine hhi.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hchoose_pos.le
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr herr_le) hideal_pos.le

/-- **Lemma A.7** (`main.tex:977-982`): for `nwPoly K ι p.e` with `GoldilocksParams p` and `a`,
`∑_{β ≠ β'} |S(β) ∩ S(β')| ≤ exp 5 * m^(2(e-k)) * ((1+ε)/2)^(2(d-k)) * choose n l`. -/
theorem nw_T2_bound [Field K] [Field E] [Fintype E] [DecidableEq E]
    (p : GoldilocksParams) (hmE : Fintype.card E = p.m) (ι : Fin p.d ↪ E) (a : Fin p.k → E) :
    let D := iteratedPDeriv (nwDerivIdx (by have := p.hke; have := p.hed; omega) a) (nwPoly K ι p.e)
    let n := p.m * p.d
    ((∑ β ∈ D.support, ∑ β' ∈ D.support.erase β, (Sset p.l β ∩ Sset p.l β').card : ℕ) : ℝ) ≤
      Real.exp 5 * (p.m : ℝ) ^ (2 * (p.e - p.k)) *
        ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * ((n.choose p.l : ℕ) : ℝ) := by
  intro D n
  have hke : p.k ≤ p.e := by have := p.hke; omega
  have hed : p.e ≤ p.d := p.hed
  have hkd : p.k ≤ p.d := hke.trans hed
  have hn_card : Fintype.card (Fin p.d × E) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, hmE, mul_comm]
  have hD_supp : D.support = (nwFiber p.e ι hkd a).image (nwTailExp p.k ι) :=
    support_iteratedPDeriv_nwPoly ι hke hed a
  have hD_hom := isHomogeneous_iteratedPDeriv (nwDerivIdx hkd a) (isHomogeneous_nwPoly K ι p.e)
  have hD_mult := isMultilinear_iteratedPDeriv (nwDerivIdx hkd a) (isMultilinear_nwPoly K ι p.e)
  have hinter_card : ∀ β ∈ D.support, ∀ β' ∈ D.support,
      (Sset p.l β ∩ Sset p.l β').card =
        (n - (2 * (p.d - p.k) - (β.support ∩ β'.support).card)).choose p.l := by
    intro β hβ β' hβ'
    have hcard_b : ∀ μ ∈ D.support, μ.support.card = p.d - p.k := by
      intro μ hμ
      have h1 := hD_hom (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply] at h1
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
      have h2 := finsetExp_sum μ.support
      rw [← eq_finsetExp_of_le_one (hD_mult.le_one hμ)] at h2
      omega
    have hset : Sset p.l β ∩ Sset p.l β' =
        (Finset.univ \ (β.support ∪ β'.support)).powersetCard p.l := by
      ext S
      simp only [Finset.mem_inter, Sset_eq_powersetCard_sdiff, Finset.mem_powersetCard,
        Finset.subset_sdiff, Finset.subset_univ, true_and, Finset.disjoint_union_right]
      tauto
    rw [hset, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      hn_card]
    have hu := Finset.card_union_add_card_inter β.support β'.support
    rw [hcard_b β hβ, hcard_b β' hβ'] at hu
    have hEq : (β.support ∪ β'.support).card = 2 * (p.d - p.k) - (β.support ∩ β'.support).card := by
      omega
    rw [hEq]
  set F := nwFiber p.e ι hkd a
  have hsum_nat : ∑ β ∈ D.support, ∑ β' ∈ D.support.erase β, (Sset p.l β ∩ Sset p.l β').card =
      ∑ p12 ∈ (F ×ˢ F).filter (fun q => q.1 ≠ q.2),
        (n - (2 * (p.d - p.k) -
          ((nwTailExp p.k ι p12.1).support ∩
            (nwTailExp p.k ι p12.2).support).card)).choose p.l := by
    rw [hD_supp]
    have hinj := nwTailExp_injective_on_fiber ι hke hed a
    rw [Finset.sum_image hinj]
    have hinner : ∀ c₁ ∈ F,
        ∑ β' ∈ (F.image (nwTailExp p.k ι)).erase (nwTailExp p.k ι c₁),
          (Sset p.l (nwTailExp p.k ι c₁) ∩ Sset p.l β').card =
        ∑ c₂ ∈ F.erase c₁,
          (n - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι c₁).support ∩ (nwTailExp p.k ι c₂).support).card)).choose p.l := by
      intro c₁ hc₁
      have herase : (F.image (nwTailExp p.k ι)).erase (nwTailExp p.k ι c₁) =
          (F.erase c₁).image (nwTailExp p.k ι) := by
        ext μ
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, c₂, hc₂, rfl⟩
          exact ⟨c₂, ⟨fun h => hne (by rw [h]), hc₂⟩, rfl⟩
        · rintro ⟨c₂, ⟨hne, hc₂⟩, rfl⟩
          exact ⟨fun h => hne (hinj hc₂ hc₁ h), c₂, hc₂, rfl⟩
      rw [herase, Finset.sum_image (fun x hx y hy =>
        hinj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy))]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      exact hinter_card _ (hD_supp ▸ Finset.mem_image_of_mem _ hc₁) _
        (hD_supp ▸ Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hc₂))
    rw [Finset.sum_congr rfl hinner]
    have hsig : ∑ x ∈ F, ∑ c₂ ∈ F.erase x,
          (n - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι x).support ∩ (nwTailExp p.k ι c₂).support).card)).choose p.l =
        ∑ q ∈ F.sigma (fun x => F.erase x),
          (n - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose p.l :=
      (Finset.sum_sigma F (fun x => F.erase x) (fun q =>
        (n - (2 * (p.d - p.k) -
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose p.l)).symm
    rw [hsig]
    symm
    refine Finset.sum_bij (fun q _ => ⟨q.1, q.2⟩) ?_ (fun _ _ _ _ h =>
      Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2)) ?_ (fun _ _ => rfl)
    · rintro ⟨c₁, c₂⟩ hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      exact Finset.mem_sigma.mpr ⟨hq.1.1, Finset.mem_erase.mpr ⟨hq.2.symm, hq.1.2⟩⟩
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_erase] at hq
      exact ⟨(q.1, q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hq.1, hq.2.2⟩, hq.2.1.symm⟩, rfl⟩
  have hpart_nat : ∑ q ∈ (F ×ˢ F).filter (fun q => q.1 ≠ q.2),
        (n - (2 * (p.d - p.k) -
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose p.l ≤
      ∑ t ∈ Finset.range (p.e - p.k),
        (p.m ^ (p.e - p.k) * (p.d - p.k).choose t * p.m ^ (p.e - (p.k + t))) *
          (n - (2 * (p.d - p.k) - t)).choose p.l := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (F ×ˢ F).filter (fun q => q.1 ≠ q.2))
      (t := Finset.range (p.e - p.k))
      (g := fun q => ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)
      (f := fun q => (n - (2 * (p.d - p.k) -
        ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose p.l)
      (fun q hq => by
        rw [Finset.mem_filter, Finset.mem_product] at hq
        exact Finset.mem_range.mpr
          (inter_nwTailExp_lt_sub_of_same_fiber ι hke hed a hq.1.1 hq.1.2 hq.2))
    rw [← hfib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hconst : ∑ q ∈ ((F ×ˢ F).filter fun q => q.1 ≠ q.2).filter
          (fun q => ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card = t),
          (n - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose p.l =
        (((F ×ˢ F).filter fun q => q.1 ≠ q.2 ∧
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card = t).card) *
          (n - (2 * (p.d - p.k) - t)).choose p.l := by
      rw [Finset.filter_filter]
      have hcongr : ∀ q ∈ (F ×ˢ F).filter (fun q => q.1 ≠ q.2 ∧
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card = t),
          (n - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose p.l =
          (n - (2 * (p.d - p.k) - t)).choose p.l := fun q hq => by
        rw [(Finset.mem_filter.mp hq).2.2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    rw [hconst]
    refine Nat.mul_le_mul_right _ ?_
    simpa [hmE, F] using card_pairs_nwFiber_agree_le ι hke hed a a t
  have hsum_R : ((∑ β ∈ D.support, ∑ β' ∈ D.support.erase β,
        (Sset p.l β ∩ Sset p.l β').card : ℕ) : ℝ) ≤
      ∑ t ∈ Finset.range (p.e - p.k),
        ((p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t))) *
          ((n - (2 * (p.d - p.k) - t)).choose p.l : ℝ) := by
    rw [hsum_nat]
    exact_mod_cast hpart_nat
  have hm_pos : (0 : ℝ) < (p.m : ℝ) := by
    have : 16 ^ 2 ≤ p.m := (Nat.pow_le_pow_left p.hd 2).trans p.hdm
    positivity
  have h1p_pos : (0 : ℝ) < 1 + p.eps := by linarith [p.heps_pos]
  have hterm_R : ∀ t ∈ Finset.range (p.e - p.k),
      ((p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t))) *
        ((n - (2 * (p.d - p.k) - t)).choose p.l : ℝ) ≤
      Real.exp 4 * (p.m : ℝ) ^ (2 * (p.e - p.k)) * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) *
        ((n.choose p.l : ℕ) : ℝ) *
        (((p.d - p.k).choose t : ℝ) * (2 / ((1 + p.eps) * (p.m : ℝ))) ^ t) := by
    intro t ht
    have ht_lt : t < p.e - p.k := Finset.mem_range.mp ht
    have ht_le : t ≤ p.d - p.k := by omega
    have hbb := (goldilocks_binom_bounds p (a := ((2 * (p.d - p.k) - t : ℕ) : ℤ)) (b := 0)
      (by omega) (by omega) (by omega)).2
    have hn' : ((n : ℤ) - ((2 * (p.d - p.k) - t : ℕ) : ℤ)).toNat = n - (2 * (p.d - p.k) - t) := by
      omega
    have hl' : ((p.l : ℤ) - 0).toNat = p.l := by omega
    rw [hn', hl'] at hbb
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero,
      zpow_natCast, zpow_neg] at hbb
    have hpow_m : (p.m : ℝ) ^ (p.e - p.k) * (p.m : ℝ) ^ (p.e - (p.k + t)) =
        (p.m : ℝ) ^ (2 * (p.e - p.k)) / (p.m : ℝ) ^ t := by
      rw [eq_div_iff (pow_pos hm_pos t).ne', ← pow_add, ← pow_add]
      congr 1; omega
    have hpow_1p : ((2 : ℝ) ^ (2 * (p.d - p.k) - t))⁻¹ * (1 + p.eps) ^ (2 * (p.d - p.k) - t) =
        ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * (2 / (1 + p.eps)) ^ t := by
      have h1 : (2 : ℝ) ^ (2 * (p.d - p.k) - t) * (2 : ℝ) ^ t = (2 : ℝ) ^ (2 * (p.d - p.k)) := by
        rw [← pow_add]; congr 1; omega
      have h2 : (1 + p.eps) ^ (2 * (p.d - p.k) - t) * (1 + p.eps) ^ t =
          (1 + p.eps) ^ (2 * (p.d - p.k)) := by
        rw [← pow_add]; congr 1; omega
      rw [div_pow, div_pow]
      field_simp [h1p_pos.ne']
      calc (1 + p.eps) ^ (2 * (p.d - p.k) - t) * 2 ^ (2 * (p.d - p.k)) * (1 + p.eps) ^ t
          = ((1 + p.eps) ^ (2 * (p.d - p.k) - t) * (1 + p.eps) ^ t) * 2 ^ (2 * (p.d - p.k)) := by
            ring
        _ = (1 + p.eps) ^ (2 * (p.d - p.k)) * (2 ^ (2 * (p.d - p.k) - t) * 2 ^ t) := by
            rw [h2, ← h1]
        _ = 2 ^ (2 * (p.d - p.k) - t) * (1 + p.eps) ^ (2 * (p.d - p.k)) * 2 ^ t := by ring
    have hstep := mul_le_mul_of_nonneg_left hbb
      (show 0 ≤ (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) *
        (p.m : ℝ) ^ (p.e - (p.k + t)) by positivity)
    refine hstep.trans_eq ?_
    rw [hpow_1p]
    have hcomb : (2 / ((1 + p.eps) * (p.m : ℝ))) ^ t =
        (2 / (1 + p.eps)) ^ t / (p.m : ℝ) ^ t := by
      rw [div_pow, div_pow, mul_pow, div_div]
    rw [hcomb]
    calc (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t)) *
          (Real.exp 4 * (((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * (2 / (1 + p.eps)) ^ t) *
            ((n.choose p.l : ℕ) : ℝ))
        = ((p.m : ℝ) ^ (p.e - p.k) * (p.m : ℝ) ^ (p.e - (p.k + t))) *
            (Real.exp 4 * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * ((n.choose p.l : ℕ) : ℝ) *
              (((p.d - p.k).choose t : ℝ) * (2 / (1 + p.eps)) ^ t)) := by ring
      _ = ((p.m : ℝ) ^ (2 * (p.e - p.k)) / (p.m : ℝ) ^ t) *
            (Real.exp 4 * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * ((n.choose p.l : ℕ) : ℝ) *
              (((p.d - p.k).choose t : ℝ) * (2 / (1 + p.eps)) ^ t)) := by rw [hpow_m]
      _ = Real.exp 4 * (p.m : ℝ) ^ (2 * (p.e - p.k)) * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) *
            ((n.choose p.l : ℕ) : ℝ) *
            (((p.d - p.k).choose t : ℝ) * ((2 / (1 + p.eps)) ^ t / (p.m : ℝ) ^ t)) := by ring
  have hgeom : ∑ t ∈ Finset.range (p.e - p.k),
        ((p.d - p.k).choose t : ℝ) * (2 / ((1 + p.eps) * (p.m : ℝ))) ^ t ≤ Real.exp 1 := by
    have hsub_sum : Finset.range (p.e - p.k) ⊆ Finset.range (p.d - p.k + 1) :=
      Finset.range_mono (by omega)
    calc ∑ t ∈ Finset.range (p.e - p.k),
            ((p.d - p.k).choose t : ℝ) * (2 / ((1 + p.eps) * (p.m : ℝ))) ^ t
        ≤ ∑ t ∈ Finset.range (p.d - p.k + 1),
            ((p.d - p.k).choose t : ℝ) * (2 / ((1 + p.eps) * (p.m : ℝ))) ^ t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sum (fun _ _ _ => by positivity)
      _ = (1 + 2 / ((1 + p.eps) * (p.m : ℝ))) ^ (p.d - p.k) := by
          rw [show (1 + 2 / ((1 + p.eps) * (p.m : ℝ))) = 2 / ((1 + p.eps) * (p.m : ℝ)) + 1 by ring,
            add_pow]
          refine Finset.sum_congr rfl fun t _ => by simp [mul_comm]
      _ ≤ (Real.exp (2 / ((1 + p.eps) * (p.m : ℝ)))) ^ (p.d - p.k) :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (2 / ((1 + p.eps) * (p.m : ℝ)))]) _
      _ = Real.exp ((p.d - p.k : ℕ) * (2 / ((1 + p.eps) * (p.m : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', div_le_one (by positivity)]
          have h1 : ((p.d - p.k : ℕ) : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast Nat.sub_le p.d p.k
          have h2 : (p.d : ℝ) ^ 2 ≤ (p.m : ℝ) := by exact_mod_cast p.hdm
          have h3 : (16 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast p.hd
          nlinarith [p.heps_pos]
  calc ((∑ β ∈ D.support, ∑ β' ∈ D.support.erase β, (Sset p.l β ∩ Sset p.l β').card : ℕ) : ℝ)
      ≤ ∑ t ∈ Finset.range (p.e - p.k),
          Real.exp 4 * (p.m : ℝ) ^ (2 * (p.e - p.k)) * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) *
            ((n.choose p.l : ℕ) : ℝ) *
            (((p.d - p.k).choose t : ℝ) * (2 / ((1 + p.eps) * (p.m : ℝ))) ^ t) :=
        hsum_R.trans (Finset.sum_le_sum hterm_R)
    _ = Real.exp 4 * (p.m : ℝ) ^ (2 * (p.e - p.k)) * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) *
          ((n.choose p.l : ℕ) : ℝ) *
          ∑ t ∈ Finset.range (p.e - p.k),
            ((p.d - p.k).choose t : ℝ) * (2 / ((1 + p.eps) * (p.m : ℝ))) ^ t :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp 4 * (p.m : ℝ) ^ (2 * (p.e - p.k)) * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) *
          ((n.choose p.l : ℕ) : ℝ) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = Real.exp 5 * (p.m : ℝ) ^ (2 * (p.e - p.k)) * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) *
          ((n.choose p.l : ℕ) : ℝ) := by
        have h41 : Real.exp 4 * Real.exp 1 = Real.exp 5 := by rw [← Real.exp_add]; norm_num
        calc Real.exp 4 * (p.m : ℝ) ^ (2 * (p.e - p.k)) *
              ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * ((n.choose p.l : ℕ) : ℝ) * Real.exp 1
            = (Real.exp 4 * Real.exp 1) * (p.m : ℝ) ^ (2 * (p.e - p.k)) *
                ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * ((n.choose p.l : ℕ) : ℝ) := by ring
          _ = Real.exp 5 * (p.m : ℝ) ^ (2 * (p.e - p.k)) *
                ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) * ((n.choose p.l : ℕ) : ℝ) := by rw [h41]

/-- **Lemma A.10** (`main.tex:1055-1060`, fixed pair of derivatives `(a, a')`):
`∑_{β ∈ ∂_a NW, β' ∈ ∂_{a'} NW, (a,β) ≠ (a',β')} |A(a,β) ∩ A(a',β')| ≤
  exp (6 + 2 * d * ε^2) * (m^(e-k) / 2^(d-k))^2 * choose n l`. -/
theorem nw_T3_pair_bound [Field K] [Field E] [Fintype E] [DecidableEq E] {α : Type*}
    [LinearOrder α] (p : GoldilocksParams) (ω : ((Fin p.d × E) →₀ ℕ) → α)
    (hmE : Fintype.card E = p.m) (ι : Fin p.d ↪ E) (a a' : Fin p.k → E) :
    let hkd : p.k ≤ p.d := by have := p.hke; have := p.hed; omega
    let Da := iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)
    let Da' := iteratedPDeriv (nwDerivIdx hkd a') (nwPoly K ι p.e)
    let n := p.m * p.d
    ((∑ β ∈ Da.support, ∑ β' ∈ Da'.support,
        if a = a' ∧ β = β' then 0
        else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
              Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card : ℕ) : ℝ) ≤
      Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) *
        ((p.m : ℝ) ^ (p.e - p.k) / (2 : ℝ) ^ (p.d - p.k)) ^ 2 * ((n.choose p.l : ℕ) : ℝ) := by
  intro hkd Da Da' n
  have hke : p.k ≤ p.e := by have := p.hke; omega
  have hed : p.e ≤ p.d := p.hed
  have hn_card : Fintype.card (Fin p.d × E) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, hmE, mul_comm]
  have hDa : Da.support = (nwFiber p.e ι hkd a).image (nwTailExp p.k ι) :=
    support_iteratedPDeriv_nwPoly ι hke hed a
  have hDa' : Da'.support = (nwFiber p.e ι hkd a').image (nwTailExp p.k ι) :=
    support_iteratedPDeriv_nwPoly ι hke hed a'
  set Fa := nwFiber p.e ι hkd a
  set Fa' := nwFiber p.e ι hkd a'
  have hsum_le_nat :
      ∑ β ∈ Da.support, ∑ β' ∈ Da'.support,
        (if a = a' ∧ β = β' then 0
        else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
              Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card) ≤
      ∑ q ∈ (Fa ×ˢ Fa').filter (fun q => q.1 ≠ q.2),
        (n - (2 * (p.d - p.k) -
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose
          (p.l + (p.d - p.k) - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)) := by
    rw [hDa, hDa', Finset.sum_image (nwTailExp_injective_on_fiber ι hke hed a)]
    have hinner : ∀ c₁ ∈ Fa,
        ∑ β' ∈ Fa'.image (nwTailExp p.k ι),
          (if a = a' ∧ nwTailExp p.k ι c₁ = β' then 0
          else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) (nwTailExp p.k ι c₁) ∩
                Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card) ≤
        ∑ c₂ ∈ Fa',
          if c₁ ≠ c₂ then
            (n - (2 * (p.d - p.k) -
              ((nwTailExp p.k ι c₁).support ∩ (nwTailExp p.k ι c₂).support).card)).choose
              (p.l + (p.d - p.k) - (2 * (p.d - p.k) -
                ((nwTailExp p.k ι c₁).support ∩ (nwTailExp p.k ι c₂).support).card))
          else 0 := by
      intro c₁ hc₁
      rw [Finset.sum_image (nwTailExp_injective_on_fiber ι hke hed a')]
      refine Finset.sum_le_sum fun c₂ hc₂ => ?_
      by_cases h12 : c₁ = c₂
      · subst h12
        have haeq : a = a' := by
          funext j
          rw [mem_nwFiber_iff] at hc₁ hc₂
          exact (hc₁ j).symm.trans (hc₂ j)
        simp [haeq]
      · simp only [h12, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hcond : a = a' ∧ nwTailExp p.k ι c₁ = nwTailExp p.k ι c₂
        · simp [hcond]
        · simp only [hcond, ↓reduceIte]
          have hproxy := card_inter_Aset_le ω p.l (isHomogeneous_nwPoly K ι p.e)
            (isMultilinear_nwPoly K ι p.e) (nwDerivIdx hkd a) (nwDerivIdx hkd a')
            (hDa ▸ Finset.mem_image_of_mem _ hc₁) (hDa' ▸ Finset.mem_image_of_mem _ hc₂)
          rwa [hn_card] at hproxy
    refine (Finset.sum_le_sum hinner).trans_eq ?_
    rw [← Finset.sum_product', Finset.sum_filter]
  have hpart_nat :
      ∑ q ∈ (Fa ×ˢ Fa').filter (fun q => q.1 ≠ q.2),
        (n - (2 * (p.d - p.k) -
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose
          (p.l + (p.d - p.k) - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)) ≤
      ∑ t ∈ Finset.range p.e,
        (p.m ^ (p.e - p.k) * (p.d - p.k).choose t * p.m ^ (p.e - (p.k + t))) *
          (n - (2 * (p.d - p.k) - t)).choose (p.l + (p.d - p.k) - (2 * (p.d - p.k) - t)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Fa ×ˢ Fa').filter (fun q => q.1 ≠ q.2))
      (t := Finset.range p.e)
      (g := fun q => ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)
      (f := fun q =>
        (n - (2 * (p.d - p.k) -
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose
          (p.l + (p.d - p.k) - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)))
      (fun q hq => by
        rw [Finset.mem_filter] at hq
        exact Finset.mem_range.mpr (inter_nwTailExp_lt_of_ne ι hq.2))
    rw [← hfib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Finset.filter_filter]
    have hcongr : ∀ q ∈ (Fa ×ˢ Fa').filter (fun q => q.1 ≠ q.2 ∧
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card = t),
        (n - (2 * (p.d - p.k) -
          ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)).choose
          (p.l + (p.d - p.k) - (2 * (p.d - p.k) -
            ((nwTailExp p.k ι q.1).support ∩ (nwTailExp p.k ι q.2).support).card)) =
        (n - (2 * (p.d - p.k) - t)).choose (p.l + (p.d - p.k) - (2 * (p.d - p.k) - t)) :=
      fun q hq => by rw [(Finset.mem_filter.mp hq).2.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    simpa [hmE, Fa, Fa'] using card_pairs_nwFiber_agree_le ι hke hed a a' t
  have hsum_R : ((∑ β ∈ Da.support, ∑ β' ∈ Da'.support,
        if a = a' ∧ β = β' then 0
        else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
              Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card : ℕ) : ℝ) ≤
      ∑ t ∈ Finset.range p.e,
        ((p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t))) *
          ((n - (2 * (p.d - p.k) - t)).choose (p.l + (p.d - p.k) - (2 * (p.d - p.k) - t)) : ℝ) := by
    exact_mod_cast hsum_le_nat.trans hpart_nat
  have hm_pos : (0 : ℝ) < (p.m : ℝ) := by
    have : 16 ^ 2 ≤ p.m := (Nat.pow_le_pow_left p.hd 2).trans p.hdm
    positivity
  have h1p_pos : (0 : ℝ) < 1 + p.eps := by linarith [p.heps_pos]
  have hbinom_t : ∀ t ∈ Finset.range p.e,
      ((n - (2 * (p.d - p.k) - t)).choose (p.l + (p.d - p.k) - (2 * (p.d - p.k) - t)) : ℝ) ≤
        Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) *
          ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (2 * (1 + p.eps)) ^ t * ((n.choose p.l : ℕ) : ℝ) := by
    intro t ht
    have ht_lt : t < p.e := Finset.mem_range.mp ht
    have hbb := (goldilocks_binom_bounds p
      (a := ((2 * (p.d - p.k) - t : ℕ) : ℤ))
      (b := ((p.d - p.k : ℕ) : ℤ) - (t : ℤ))
      (by omega) (by omega) (by omega)).2
    have hn' : ((n : ℤ) - ((2 * (p.d - p.k) - t : ℕ) : ℤ)).toNat = n - (2 * (p.d - p.k) - t) := by
      omega
    have hl' : ((p.l : ℤ) - (((p.d - p.k : ℕ) : ℤ) - (t : ℤ))).toNat =
        p.l + (p.d - p.k) - (2 * (p.d - p.k) - t) := by
      have ⟨_, _, _, _, h4dl, _⟩ := goldilocks_n_bounds p
      have := p.hke
      omega
    rw [hn', hl'] at hbb
    have hab_eq : (((2 * (p.d - p.k) - t : ℕ) : ℤ) - 2 * (((p.d - p.k : ℕ) : ℤ) - (t : ℤ))) =
        (t : ℤ) := by have := p.hke; omega
    have hna_le : ((((p.d - p.k : ℕ) : ℤ) - (t : ℤ)).natAbs : ℝ) ≤ (p.d : ℝ) := by
      exact_mod_cast (by omega : ((((p.d - p.k : ℕ) : ℤ) - (t : ℤ)).natAbs) ≤ p.d)
    have herr_mono :
        Real.exp (4 + 2 * ((((p.d - p.k : ℕ) : ℤ) - (t : ℤ)).natAbs : ℝ) * p.eps ^ 2) ≤
        Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p.eps])
    rw [hab_eq, zpow_natCast, zpow_neg, zpow_natCast] at hbb
    have h2pow : ((2 : ℝ) ^ (2 * (p.d - p.k) - t))⁻¹ * (1 + p.eps) ^ t =
        ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (2 * (1 + p.eps)) ^ t := by
      have h1 : (2 : ℝ) ^ (2 * (p.d - p.k) - t) * (2 : ℝ) ^ t = (2 : ℝ) ^ (2 * (p.d - p.k)) := by
        rw [← pow_add]; congr 1; have := p.hke; omega
      rw [mul_pow]
      field_simp
      rw [← pow_add]
      congr 1
      have := p.hke
      omega
    rw [h2pow] at hbb
    refine hbb.trans ?_
    have hfac_nn : 0 ≤ ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (2 * (1 + p.eps)) ^ t := by
      have : 0 ≤ 2 * (1 + p.eps) := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right herr_mono hfac_nn) (Nat.cast_nonneg (n.choose p.l))
    linarith [show Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) *
        (((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (2 * (1 + p.eps)) ^ t) * ((n.choose p.l : ℕ) : ℝ) =
      Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) *
        ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (2 * (1 + p.eps)) ^ t * ((n.choose p.l : ℕ) : ℝ) by ring]
  have hinner_sum : ∑ t ∈ Finset.range p.e,
        (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t)) *
          (2 * (1 + p.eps)) ^ t ≤
      (Real.exp 1 + 1) * (p.m : ℝ) ^ (2 * (p.e - p.k)) := by
    have hsplit : Finset.range p.e =
        (Finset.range p.e).filter (fun t => t ≤ p.e - p.k) ∪
        (Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
    have hpart1 : ∑ t ∈ (Finset.range p.e).filter (fun t => t ≤ p.e - p.k),
          (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t)) *
            (2 * (1 + p.eps)) ^ t ≤
        Real.exp 1 * (p.m : ℝ) ^ (2 * (p.e - p.k)) := by
      have hterm1 : ∀ t ∈ (Finset.range p.e).filter (fun t => t ≤ p.e - p.k),
          (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t)) *
            (2 * (1 + p.eps)) ^ t =
          (p.m : ℝ) ^ (2 * (p.e - p.k)) *
            (((p.d - p.k).choose t : ℝ) * (2 * (1 + p.eps) / (p.m : ℝ)) ^ t) := by
        intro t ht
        have htle : t ≤ p.e - p.k := (Finset.mem_filter.mp ht).2
        have hpow : (p.m : ℝ) ^ (p.e - p.k) * (p.m : ℝ) ^ (p.e - (p.k + t)) =
            (p.m : ℝ) ^ (2 * (p.e - p.k)) / (p.m : ℝ) ^ t := by
          rw [eq_div_iff (pow_pos hm_pos t).ne', ← pow_add, ← pow_add]
          congr 1; omega
        rw [div_pow]
        calc (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) *
              (p.m : ℝ) ^ (p.e - (p.k + t)) * (2 * (1 + p.eps)) ^ t
            = ((p.m : ℝ) ^ (p.e - p.k) * (p.m : ℝ) ^ (p.e - (p.k + t))) *
                (((p.d - p.k).choose t : ℝ) * (2 * (1 + p.eps)) ^ t) := by ring
          _ = ((p.m : ℝ) ^ (2 * (p.e - p.k)) / (p.m : ℝ) ^ t) *
                (((p.d - p.k).choose t : ℝ) * (2 * (1 + p.eps)) ^ t) := by rw [hpow]
          _ = (p.m : ℝ) ^ (2 * (p.e - p.k)) *
                (((p.d - p.k).choose t : ℝ) * ((2 * (1 + p.eps)) ^ t / (p.m : ℝ) ^ t)) := by ring
      rw [Finset.sum_congr rfl hterm1, ← Finset.mul_sum, mul_comm (Real.exp 1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub1 : (Finset.range p.e).filter (fun t => t ≤ p.e - p.k) ⊆
          Finset.range (p.d - p.k + 1) := by
        intro t ht
        have htle := (Finset.mem_filter.mp ht).2
        exact Finset.mem_range.mpr (by omega)
      calc ∑ t ∈ (Finset.range p.e).filter (fun t => t ≤ p.e - p.k),
              ((p.d - p.k).choose t : ℝ) * (2 * (1 + p.eps) / (p.m : ℝ)) ^ t
          ≤ ∑ t ∈ Finset.range (p.d - p.k + 1),
              ((p.d - p.k).choose t : ℝ) * (2 * (1 + p.eps) / (p.m : ℝ)) ^ t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
        _ = (1 + 2 * (1 + p.eps) / (p.m : ℝ)) ^ (p.d - p.k) := by
            rw [show (1 + 2 * (1 + p.eps) / (p.m : ℝ)) = 2 * (1 + p.eps) / (p.m : ℝ) + 1 by ring,
              add_pow]
            refine Finset.sum_congr rfl fun t _ => by simp [mul_comm]
        _ ≤ (Real.exp (2 * (1 + p.eps) / (p.m : ℝ))) ^ (p.d - p.k) :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (2 * (1 + p.eps) / (p.m : ℝ))]) _
        _ = Real.exp ((p.d - p.k : ℕ) * (2 * (1 + p.eps) / (p.m : ℝ))) :=
            (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.mpr
            rw [mul_div_assoc', div_le_one hm_pos]
            have h1 : ((p.d - p.k : ℕ) : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast Nat.sub_le p.d p.k
            have h2 : (p.d : ℝ) ^ 2 ≤ (p.m : ℝ) := by exact_mod_cast p.hdm
            have h3 : (16 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast p.hd
            nlinarith [p.heps_le]
    have hpart2 : ∑ t ∈ (Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k),
          (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t)) *
            (2 * (1 + p.eps)) ^ t ≤
        (p.m : ℝ) ^ (2 * (p.e - p.k)) := by
      rcases Nat.eq_zero_or_pos p.e with he0 | hepos
      · simp [he0]
      have hterm2 : ∀ t ∈ (Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k),
          (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t)) *
            (2 * (1 + p.eps)) ^ t ≤
          (p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ (p.e - 1) := by
        intro t ht
        have hlt : t < p.e := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hgt : p.e - p.k < t := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2
        have hsub0 : p.e - (p.k + t) = 0 := by omega
        rw [hsub0, pow_zero, mul_one]
        have hch : ((p.d - p.k).choose t : ℝ) ≤ (p.d : ℝ) ^ t := by
          have hnat : (p.d - p.k).choose t ≤ p.d ^ t := by
            calc (p.d - p.k).choose t
                = (p.d - p.k).descFactorial t / t.factorial :=
                  Nat.choose_eq_descFactorial_div_factorial _ _
              _ ≤ (p.d - p.k).descFactorial t := Nat.div_le_self _ _
              _ ≤ (p.d - p.k) ^ t := Nat.descFactorial_le_pow _ _
              _ ≤ p.d ^ t := Nat.pow_le_pow_left (Nat.sub_le _ _) t
          exact_mod_cast hnat
        have h21 : 2 * (1 + p.eps) ≤ 3 := by linarith [p.heps_le]
        have h3d : (1 : ℝ) ≤ 3 * (p.d : ℝ) := by
          have : (16 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast p.hd
          linarith
        calc (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (2 * (1 + p.eps)) ^ t
            = (p.m : ℝ) ^ (p.e - p.k) * (((p.d - p.k).choose t : ℝ) * (2 * (1 + p.eps)) ^ t) := by
              ring
          _ ≤ (p.m : ℝ) ^ (p.e - p.k) * ((p.d : ℝ) ^ t * (3 : ℝ) ^ t) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hch (pow_le_pow_left₀ (by positivity) h21 t) (by positivity)
                (by positivity)
          _ = (p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ t := by rw [← mul_pow, mul_comm (3 : ℝ)]
          _ ≤ (p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ (p.e - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3d (by omega)) (by positivity)
      have hcard_le : (((Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k)).card : ℝ) ≤
          (p.d : ℝ) := by
        have h1 : ((Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k)).card ≤ p.d :=
          (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact p.hed)
        exact_mod_cast h1
      have h3d_le_m : (3 * (p.d : ℝ)) ^ p.e ≤ (p.m : ℝ) ^ (p.e - p.k) := by
        have hnat : (3 * p.d) ^ p.e ≤ p.m ^ (p.e - p.k) := by
          have hsq : ((3 * p.d) ^ p.e) ^ 2 ≤ (p.m ^ (p.e - p.k)) ^ 2 := by
            have h3e : 3 * p.e ≤ 4 * (p.e - p.k) := by have := p.hke; omega
            have hd9 : 9 ≤ p.d := by have := p.hd; omega
            calc ((3 * p.d) ^ p.e) ^ 2 = 9 ^ p.e * p.d ^ (2 * p.e) := by
                  rw [← pow_mul, mul_pow, show (3 : ℕ) ^ (p.e * 2) = 9 ^ p.e by
                    rw [mul_comm, pow_mul]; norm_num, mul_comm p.e 2]
              _ ≤ p.d ^ p.e * p.d ^ (2 * p.e) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd9 p.e)
              _ = p.d ^ (3 * p.e) := by rw [← pow_add]; congr 1; omega
              _ ≤ p.d ^ (4 * (p.e - p.k)) := Nat.pow_le_pow_right (by have := p.hd; omega) h3e
              _ = (p.d ^ 2) ^ (2 * (p.e - p.k)) := by rw [← pow_mul]; congr 1; omega
              _ ≤ p.m ^ (2 * (p.e - p.k)) := Nat.pow_le_pow_left p.hdm _
              _ = (p.m ^ (p.e - p.k)) ^ 2 := by rw [← pow_mul, mul_comm 2]
          by_contra hlt
          push Not at hlt
          have hsq' : (p.m ^ (p.e - p.k)) ^ 2 < ((3 * p.d) ^ p.e) ^ 2 :=
            Nat.pow_lt_pow_left hlt (by norm_num)
          omega
        exact_mod_cast hnat
      calc ∑ t ∈ (Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k),
              (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) *
                (p.m : ℝ) ^ (p.e - (p.k + t)) * (2 * (1 + p.eps)) ^ t
          ≤ ∑ _t ∈ (Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k),
              (p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ (p.e - 1) :=
            Finset.sum_le_sum hterm2
        _ = (((Finset.range p.e).filter (fun t => ¬ t ≤ p.e - p.k)).card : ℝ) *
              ((p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ (p.e - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p.d : ℝ) * ((p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ (p.e - 1)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ ≤ (3 * (p.d : ℝ)) * ((p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ (p.e - 1)) :=
            mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) p.d]) (by positivity)
        _ = (p.m : ℝ) ^ (p.e - p.k) * (3 * (p.d : ℝ)) ^ p.e := by
            have h3pow : (3 * (p.d : ℝ)) ^ p.e =
                (3 * (p.d : ℝ)) ^ (p.e - 1) * (3 * (p.d : ℝ)) := by
              rw [← pow_succ, Nat.sub_add_cancel hepos]
            rw [h3pow]
            ring
        _ ≤ (p.m : ℝ) ^ (p.e - p.k) * (p.m : ℝ) ^ (p.e - p.k) :=
            mul_le_mul_of_nonneg_left h3d_le_m (by positivity)
        _ = (p.m : ℝ) ^ (2 * (p.e - p.k)) := by rw [← pow_add, two_mul]
    linarith
  have hexp_const : Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * (Real.exp 1 + 1) ≤
      Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) := by
    have h1 : Real.exp 1 + 1 ≤ Real.exp 2 := by
      have hsq : (1 : ℝ) + 2 + 2 ^ 2 / 2 ≤ Real.exp 2 :=
        Real.quadratic_le_exp_of_nonneg (by norm_num)
      have hneg3 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      have h3 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        rw [show (1 / 3 : ℝ) = -(-(1 / 3 : ℝ)) by norm_num, Real.exp_neg]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hneg3
        linarith [show (2 / 3 : ℝ)⁻¹ = 3 / 2 by norm_num]
      have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hbound : Real.exp 1 ≤ 27 / 8 := by
        rw [hcube]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le h3 3).trans (by norm_num)
      linarith
    calc Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * (Real.exp 1 + 1)
        ≤ Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * Real.exp 2 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
  have hpow2 : ((p.m : ℝ) ^ (p.e - p.k) / (2 : ℝ) ^ (p.d - p.k)) ^ 2 =
      ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (p.m : ℝ) ^ (2 * (p.e - p.k)) := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (p.e - p.k) 2, mul_comm (p.d - p.k) 2,
      div_eq_mul_inv, mul_comm]
  calc ((∑ β ∈ Da.support, ∑ β' ∈ Da'.support,
          if a = a' ∧ β = β' then 0
          else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
                Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card : ℕ) : ℝ)
      ≤ ∑ t ∈ Finset.range p.e,
          ((p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t))) *
            (Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) *
              ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (2 * (1 + p.eps)) ^ t * ((n.choose p.l : ℕ) : ℝ)) :=
        hsum_R.trans (Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hbinom_t t ht) (by positivity))
    _ = Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ *
          ((n.choose p.l : ℕ) : ℝ) *
          ∑ t ∈ Finset.range p.e,
            (p.m : ℝ) ^ (p.e - p.k) * ((p.d - p.k).choose t : ℝ) * (p.m : ℝ) ^ (p.e - (p.k + t)) *
              (2 * (1 + p.eps)) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
    _ ≤ Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * ((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ *
          ((n.choose p.l : ℕ) : ℝ) * ((Real.exp 1 + 1) * (p.m : ℝ) ^ (2 * (p.e - p.k))) :=
        mul_le_mul_of_nonneg_left hinner_sum (by positivity)
    _ = (Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * (Real.exp 1 + 1)) *
          (((2 : ℝ) ^ (2 * (p.d - p.k)))⁻¹ * (p.m : ℝ) ^ (2 * (p.e - p.k))) *
          ((n.choose p.l : ℕ) : ℝ) := by ring
    _ ≤ Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) *
          ((p.m : ℝ) ^ (p.e - p.k) / (2 : ℝ) ^ (p.d - p.k)) ^ 2 * ((n.choose p.l : ℕ) : ℝ) := by
        rw [hpow2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hexp_const (by positivity)) (Nat.cast_nonneg _)

/-- **Counterexample to the literal `k = O(√d)` quantifier in Lemma 5.3**
(`main.tex:479-489`, `main.tex:804-813`): taking `k = 0` (which satisfies `k = O(√d)`) makes
`m^0 = 1 < (1 + ε)^(2d)` for every `d ≥ 1`, `m : ℕ`, and `ε > 0`, so the constraint
$m^k \ge (1 + \epsilon)^{2(d-k)}$ has no solution at `k = 0`. -/
theorem lem_ks_tight_bound_k_zero_counterexample {d m : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ((m : ℝ) ^ (0 : ℕ)) < (1 + ε) ^ (2 * (d - 0)) := by
  simp only [pow_zero, Nat.sub_zero]
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  exact one_lt_pow₀ h1 (by omega)

/-- **Repaired parameter existence for Lemma 5.3** (`main.tex:479-489`, `main.tex:804-813`): for
any `d ≥ 16`, `m ≥ d^2`, and `k` in the `Θ(√d)` regime (`1 ≤ k`, `2 * k * log m ≤ d - k`,
`(3 * k + 1) * log m ≤ (d - k) * log (8/5)`), there exist `e, l, ε` forming a valid
`GoldilocksParams` with `slack = m` and `ε = k * log m / (2 * (d - k))`. -/
theorem exists_goldilocksParams_of_k {d m k : ℕ} (hd : 16 ≤ d) (hdm : d ^ 2 ≤ m)
    (hk1 : 1 ≤ k) (hke_lo : 4 * k ≤ d)
    (hlog_hi : 2 * (k : ℝ) * Real.log (m : ℝ) ≤ ((d - k : ℕ) : ℝ))
    (hlog_e : (3 * (k : ℝ) + 1) * Real.log (m : ℝ) ≤ ((d - k : ℕ) : ℝ) * Real.log (8 / 5 : ℝ)) :
    ∃ p : GoldilocksParams,
      p.d = d ∧ p.m = m ∧ p.k = k ∧ p.slack = (m : ℝ) ∧
      p.eps = (k : ℝ) * Real.log (m : ℝ) / (2 * ((d - k : ℕ) : ℝ)) := by
  have hm16 : 256 ≤ m := by
    have : 16 ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
    omega
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hdk_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - k)
  set ε : ℝ := (k : ℝ) * Real.log (m : ℝ) / (2 * ((d - k : ℕ) : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  set target : ℝ := (2 / (1 + ε)) ^ (d - k)
  have h85 : (8 / 5 : ℝ) ≤ 2 / (1 + ε) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by linarith)]
    linarith
  have htarget_ge1 : (1 : ℝ) ≤ target :=
    one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 8 / 5).trans h85)
  set x : ℝ := Real.log target / Real.log (m : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg htarget_ge1) hlogm_pos.le
  set r : ℕ := Nat.floor x
  set e : ℕ := k + r
  have hr_le : (r : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (r : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmr_le : (m : ℝ) ^ r ≤ target := by
    have h1 : (r : ℝ) * Real.log (m : ℝ) ≤ Real.log target := (le_div_iff₀ hlogm_pos).mp hr_le
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one htarget_ge1), Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans hm_gt1)] at h2
    exact h2
  have htarget_lt : target < (m : ℝ) ^ (r + 1) := by
    have h1 : Real.log target < ((r : ℝ) + 1) * Real.log (m : ℝ) := (div_lt_iff₀ hlogm_pos).mp hx_lt
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one htarget_ge1),
      show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hm_gt1)] at h2
    exact h2
  have h3k_le_r : 3 * k ≤ r := by
    have hlogt : ((d - k : ℕ) : ℝ) * Real.log (8 / 5 : ℝ) ≤ Real.log target := by
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h85) (Nat.cast_nonneg _)
    have hx_ge : (3 * (k : ℝ) + 1) ≤ x :=
      (le_div_iff₀ hlogm_pos).mpr (hlog_e.trans hlogt)
    have : (3 * (k : ℝ)) < (r : ℝ) + 1 := by linarith
    have : 3 * k < r + 1 := by exact_mod_cast this
    omega
  have hr_le_dk : r ≤ d - k := by
    by_contra hgt
    push Not at hgt
    have hlt1 : target < (m : ℝ) ^ (d - k) := by
      have h2m : 2 / (1 + ε) < (m : ℝ) := by
        have hle2 : 2 / (1 + ε) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith [show (2 : ℝ) < (m : ℝ) by exact_mod_cast (by omega : 2 < m)]
      exact pow_lt_pow_left₀ h2m (by positivity) (by omega : d - k ≠ 0)
    have hle2 : (m : ℝ) ^ (d - k) ≤ (m : ℝ) ^ r :=
      pow_le_pow_right₀ hm_gt1.le (by omega)
    linarith
  have hgold1 : (1 + ε) ^ (2 * (d - k)) ≤ (m : ℝ) ^ k := by
    calc (1 + ε) ^ (2 * (d - k))
        ≤ (Real.exp ε) ^ (2 * (d - k)) := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp ε]) _
      _ = Real.exp ((2 * (d - k) : ℕ) * ε) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((k : ℝ) * Real.log (m : ℝ)) := by
          congr 1
          simp only [ε, Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hdk_pos.ne']
      _ = (m : ℝ) ^ k := by
          rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hm_gt1)]
  set l : ℕ := Nat.floor (((m * d : ℕ) : ℝ) / 2 * (1 - ε))
  have hl_nn : 0 ≤ ((m * d : ℕ) : ℝ) / 2 * (1 - ε) := by
    have : 0 ≤ 1 - ε := by linarith
    positivity
  refine ⟨{
    d := d, m := m, e := e, k := k, l := l, eps := ε, slack := (m : ℝ)
    hd := hd, hdm := hdm, hke := by omega, hed := by omega
    heps_pos := hε_pos, heps_le := hε_le
    hslack := hm_gt1.le
    hl_lo := by linarith [Nat.lt_floor_add_one (((m * d : ℕ) : ℝ) / 2 * (1 - ε))]
    hl_hi := by linarith [Nat.floor_le hl_nn]
    hgold1 := hgold1
    hgold2_lo := by
      have hek : e - k = r := by omega
      rw [hek, div_le_iff₀ (zero_lt_one.trans hm_gt1), ← pow_succ]
      exact htarget_lt.le
    hgold2_hi := by
      have hek : e - k = r := by omega
      rw [hek]
      exact hmr_le.trans (le_mul_of_one_le_left (by positivity) hm_gt1.le)
  }, rfl, rfl, rfl, rfl, rfl⟩

/-- **Explicit Lemma 5.3** (`main.tex:479-489`, `main.tex:804-813`, projected shifted partial
derivatives): for any `GoldilocksParams p` and any field `K`,
`Γ^{PSD}_{k,ℓ}(NW_{d,m,e}) ≥ choose n (l + d - k) / (16 * exp(36 + 4 * d * ε^2) * slack^6)`. -/
theorem projectedShiftedPartials_nw_ge [Field K] [Field E] [Fintype E]
    (p : GoldilocksParams) (hmE : Fintype.card E = p.m) (ι : Fin p.d ↪ E) :
    let n := p.m * p.d
    ((n.choose (p.l + (p.d - p.k)) : ℕ) : ℝ) /
        (16 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
      (projectedShiftedPartialsMeasure p.k p.l (nwPoly K ι p.e) : ℝ) := by
  classical
  intro n
  have hke : p.k ≤ p.e := by have := p.hke; omega
  have hed : p.e ≤ p.d := p.hed
  have hkd : p.k ≤ p.d := hke.trans hed
  have hn_card : Fintype.card (Fin p.d × E) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, hmE, mul_comm]
  have hln : p.l ≤ n := (goldilocks_n_bounds p).2.2.2.1
  have hchoose_pos : (0 : ℝ) < ((n.choose p.l : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hln)
  have h1p_pos : (0 : ℝ) < 1 + p.eps := by linarith [p.heps_pos]
  have hslack_ge1 : 1 ≤ p.slack := p.hslack
  have hslack_pos : 0 < p.slack := lt_of_lt_of_le zero_lt_one hslack_ge1
  set R : ℝ := (p.m : ℝ) ^ (p.e - p.k) * ((1 + p.eps) / 2) ^ (p.d - p.k)
  have hR_lo : 1 / p.slack ≤ R := by
    have hlo := p.hgold2_lo
    have hinv : ((1 + p.eps) / 2) ^ (p.d - p.k) = ((2 / (1 + p.eps)) ^ (p.d - p.k))⁻¹ := by
      rw [← inv_pow, inv_div]
    have hpos : 0 < (2 / (1 + p.eps)) ^ (p.d - p.k) := by positivity
    dsimp only [R]
    rw [div_eq_mul_inv, one_mul, hinv]
    have h2 := mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hpos.le)
    rw [div_eq_mul_inv, mul_assoc, mul_comm p.slack⁻¹, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul] at h2
    exact h2
  have hR_hi : R ≤ p.slack := by
    have hhi := p.hgold2_hi
    have hinv : ((1 + p.eps) / 2) ^ (p.d - p.k) = ((2 / (1 + p.eps)) ^ (p.d - p.k))⁻¹ := by
      rw [← inv_pow, inv_div]
    have hpos : 0 < (2 / (1 + p.eps)) ^ (p.d - p.k) := by positivity
    dsimp only [R]
    rw [hinv]
    have h2 := mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hpos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at h2
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_lo
  let eIdx : (Fin p.d × E) ≃ Fin n := Fintype.equivFinOfCardEq hn_card
  let ω : ((Fin p.d × E) →₀ ℕ) → Lex (Fin n → ℕ) := fun μ => toLex fun i => μ (eIdx.symm i)
  have hω : Function.Injective ω := by
    intro μ₁ μ₂ h
    ext v
    have hfun : (fun i => μ₁ (eIdx.symm i)) = (fun i => μ₂ (eIdx.symm i)) :=
      Equiv.injective toLex h
    simpa using congrFun hfun (eIdx v)
  -- Step 1: Lower bound `∑_{β ∈ supp(∂_a NW)} |A(a, β)|` for EVERY `a : Fin p.k → E`.
  have hA_sum_a : ∀ a : Fin p.k → E,
      ((n.choose p.l : ℕ) : ℝ) / (2 * Real.exp 13 * p.slack ^ 2) ≤
        ((∑ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
            (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β).card : ℕ) : ℝ) := by
    intro a
    set Da := iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)
    have hS1_eq : ∑ β ∈ Da.support, (Sset p.l β).card =
        p.m ^ (p.e - p.k) * (n - (p.d - p.k)).choose p.l := by
      have hcard_b : ∀ β ∈ Da.support, β.support.card = p.d - p.k := by
        intro β hβ
        have hhom := isHomogeneous_iteratedPDeriv (nwDerivIdx hkd a)
          (isHomogeneous_nwPoly K ι p.e) (MvPolynomial.mem_support_iff.mp hβ)
        rw [Finsupp.weight_apply] at hhom
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hhom
        have hml := (isMultilinear_iteratedPDeriv (nwDerivIdx hkd a)
          (isMultilinear_nwPoly K ι p.e)).le_one hβ
        have hfs := finsetExp_sum β.support
        rw [← eq_finsetExp_of_le_one hml] at hfs
        omega
      rw [sum_card_Sset_eq p.l (nwPoly K ι p.e) (nwDerivIdx hkd a) hcard_b,
        card_support_iteratedPDeriv_nwPoly ι hke hed a, hmE, hn_card]
    set T1 : ℝ := ((∑ β ∈ Da.support, (Sset p.l β).card : ℕ) : ℝ)
    set T2 : ℝ := ((∑ β ∈ Da.support, ∑ β' ∈ Da.support.erase β,
      (Sset p.l β ∩ Sset p.l β').card : ℕ) : ℝ)
    have hT1_lo : Real.exp (-4) * R * ((n.choose p.l : ℕ) : ℝ) ≤ T1 := by
      dsimp only [T1, R]
      rw [hS1_eq, Nat.cast_mul, Nat.cast_pow]
      have hbb := (goldilocks_binom_bounds p (a := ((p.d - p.k : ℕ) : ℤ)) (b := 0)
        (by omega) (by omega) (by omega)).1
      have hn' : ((n : ℤ) - ((p.d - p.k : ℕ) : ℤ)).toNat = n - (p.d - p.k) := by omega
      have hl' : ((p.l : ℤ) - 0).toNat = p.l := by omega
      rw [hn', hl'] at hbb
      simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero,
        zpow_natCast, zpow_neg] at hbb
      have h1 : ((2 : ℝ) ^ (p.d - p.k))⁻¹ * (1 + p.eps) ^ (p.d - p.k) =
          ((1 + p.eps) / 2) ^ (p.d - p.k) := by rw [div_pow, div_eq_mul_inv, mul_comm]
      rw [h1] at hbb
      have hmul := mul_le_mul_of_nonneg_left hbb (show 0 ≤ (p.m : ℝ) ^ (p.e - p.k) by positivity)
      linarith [show (p.m : ℝ) ^ (p.e - p.k) *
          (Real.exp (-4) * ((1 + p.eps) / 2) ^ (p.d - p.k) * ((n.choose p.l : ℕ) : ℝ)) =
        Real.exp (-4) * ((p.m : ℝ) ^ (p.e - p.k) * ((1 + p.eps) / 2) ^ (p.d - p.k)) *
          ((n.choose p.l : ℕ) : ℝ) by ring]
    have hT2_hi : T2 ≤ Real.exp 5 * R ^ 2 * ((n.choose p.l : ℕ) : ℝ) := by
      have hraw := nw_T2_bound (K := K) p hmE ι a
      have hR2 : R ^ 2 = (p.m : ℝ) ^ (2 * (p.e - p.k)) * ((1 + p.eps) / 2) ^ (2 * (p.d - p.k)) := by
        dsimp only [R]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (p.e - p.k) 2, mul_comm (p.d - p.k) 2]
      rw [hR2]
      linarith
    have hT1_pos : 0 < T1 := lt_of_lt_of_le (by positivity) hT1_lo
    have hT2_le_T1 : T2 ≤ Real.exp 9 * p.slack * T1 := by
      calc T2 ≤ Real.exp 5 * R ^ 2 * ((n.choose p.l : ℕ) : ℝ) := hT2_hi
        _ = Real.exp 9 * R * (Real.exp (-4) * R * ((n.choose p.l : ℕ) : ℝ)) := by
            have : Real.exp 9 * Real.exp (-4) = Real.exp 5 := by rw [← Real.exp_add]; norm_num
            calc Real.exp 5 * R ^ 2 * ((n.choose p.l : ℕ) : ℝ)
                = (Real.exp 9 * Real.exp (-4)) * R ^ 2 * ((n.choose p.l : ℕ) : ℝ) := by rw [this]
              _ = Real.exp 9 * R * (Real.exp (-4) * R * ((n.choose p.l : ℕ) : ℝ)) := by ring
        _ ≤ Real.exp 9 * p.slack * T1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_hi (Real.exp_pos _).le) hT1_lo
              (by positivity) (by positivity)
    have hden_le : T1 + T2 ≤ 2 * Real.exp 9 * p.slack * T1 := by
      have h1 : (1 : ℝ) ≤ Real.exp 9 * p.slack := by
        have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 9)
        nlinarith
      nlinarith
    have hcs := sq_div_add_le_card_biUnion Da.support (Sset p.l) hT1_pos
    have hAs : ((Da.support.biUnion (Sset p.l)).card : ℝ) ≤
        ((∑ β ∈ Da.support, (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_Sset_le_sum_card_Aset hω p.l (isMultilinear_nwPoly K ι p.e)
        (nwDerivIdx hkd a)
    have hstep1 : T1 / (2 * Real.exp 9 * p.slack) ≤ T1 ^ 2 / (T1 + T2) := by
      have hden_pos : 0 < T1 + T2 := by have : (0 : ℝ) ≤ T2 := Nat.cast_nonneg _; linarith
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    have hstep2 : ((n.choose p.l : ℕ) : ℝ) / (2 * Real.exp 13 * p.slack ^ 2) ≤
        T1 / (2 * Real.exp 9 * p.slack) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp13 : Real.exp 9 * Real.exp 4 = Real.exp 13 := by rw [← Real.exp_add]; norm_num
      have hT1_ge : ((n.choose p.l : ℕ) : ℝ) / (Real.exp 4 * p.slack) ≤ T1 := by
        refine le_trans ?_ hT1_lo
        rw [Real.exp_neg]
        calc ((n.choose p.l : ℕ) : ℝ) / (Real.exp 4 * p.slack)
            = (Real.exp 4)⁻¹ * (1 / p.slack) * ((n.choose p.l : ℕ) : ℝ) := by field_simp
          _ ≤ (Real.exp 4)⁻¹ * R * ((n.choose p.l : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hR_lo (by positivity)) hchoose_pos.le
      have hT1_mul : ((n.choose p.l : ℕ) : ℝ) ≤ T1 * (Real.exp 4 * p.slack) :=
        (div_le_iff₀ (by positivity)).mp hT1_ge
      calc ((n.choose p.l : ℕ) : ℝ) * (2 * Real.exp 9 * p.slack)
          ≤ (T1 * (Real.exp 4 * p.slack)) * (2 * Real.exp 9 * p.slack) :=
            mul_le_mul_of_nonneg_right hT1_mul (by positivity)
        _ = T1 * (2 * (Real.exp 9 * Real.exp 4) * p.slack ^ 2) := by ring
        _ = T1 * (2 * Real.exp 13 * p.slack ^ 2) := by rw [hexp13]
    exact (hstep2.trans hstep1).trans (hcs.trans hAs)
  -- Step 2: Pick a subset `Δa ⊆ Fin p.k → E` of cardinality `NΔ = ⌊(1 + ε)^(2*(d-k))⌋`.
  set targetΔ : ℝ := (1 + p.eps) ^ (2 * (p.d - p.k))
  have htarget_ge1 : (1 : ℝ) ≤ targetΔ := one_le_pow₀ (by linarith [p.heps_pos])
  set NΔ : ℕ := Nat.floor targetΔ
  have hNΔ_pos : 1 ≤ NΔ := Nat.le_floor (by exact_mod_cast htarget_ge1)
  have hNΔ_le_target : (NΔ : ℝ) ≤ targetΔ := Nat.floor_le (by positivity)
  have hNΔ_ge_half : targetΔ / 2 ≤ (NΔ : ℝ) := by
    have h1 := Nat.lt_floor_add_one targetΔ
    have h2 : (1 : ℝ) ≤ (NΔ : ℝ) := by exact_mod_cast hNΔ_pos
    linarith
  have hNΔ_le_card : NΔ ≤ (Finset.univ : Finset (Fin p.k → E)).card := by
    rw [Finset.card_univ, Fintype.card_fun, hmE, Fintype.card_fin]
    have hleR : (NΔ : ℝ) ≤ (p.m : ℝ) ^ p.k := hNΔ_le_target.trans p.hgold1
    exact_mod_cast hleR
  obtain ⟨Δa, _, hΔa_card⟩ := Finset.exists_subset_card_eq hNΔ_le_card
  -- Step 3: Index family `Δa.sigma ...` and apply `sq_div_add_le_card_biUnion`.
  let idxSet : Finset ((a : Fin p.k → E) × ((Fin p.d × E) →₀ ℕ)) :=
    Δa.sigma fun a => (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support
  let fam : ((a : Fin p.k → E) × ((Fin p.d × E) →₀ ℕ)) → Finset ((Fin p.d × E) →₀ ℕ) :=
    fun x => Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd x.1) x.2
  set S1 : ℝ := ((∑ x ∈ idxSet, (fam x).card : ℕ) : ℝ)
  set S2 : ℝ := ((∑ x ∈ idxSet, ∑ y ∈ idxSet.erase x, (fam x ∩ fam y).card : ℕ) : ℝ)
  have hS1_ge : (NΔ : ℝ) * ((n.choose p.l : ℕ) : ℝ) / (2 * Real.exp 13 * p.slack ^ 2) ≤ S1 := by
    have hsig : ∑ x ∈ idxSet, (fam x).card =
        ∑ a ∈ Δa, ∑ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
          (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β).card := Finset.sum_sigma _ _ _
    dsimp only [S1]
    rw [hsig, Nat.cast_sum]
    calc (NΔ : ℝ) * ((n.choose p.l : ℕ) : ℝ) / (2 * Real.exp 13 * p.slack ^ 2)
        = ∑ _a ∈ Δa, ((n.choose p.l : ℕ) : ℝ) / (2 * Real.exp 13 * p.slack ^ 2) := by
          rw [Finset.sum_const, hΔa_card, nsmul_eq_mul, mul_div_assoc]
      _ ≤ ∑ a ∈ Δa, ((∑ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
            (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β).card : ℕ) : ℝ) :=
          Finset.sum_le_sum fun a _ => hA_sum_a a
  have hS2_le : S2 ≤ (NΔ : ℝ) * p.slack ^ 2 * Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) *
      ((n.choose p.l : ℕ) : ℝ) := by
    have hS2_eq : ∑ x ∈ idxSet, ∑ y ∈ idxSet.erase x, (fam x ∩ fam y).card =
        ∑ a ∈ Δa, ∑ a' ∈ Δa,
          ∑ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
          ∑ β' ∈ (iteratedPDeriv (nwDerivIdx hkd a') (nwPoly K ι p.e)).support,
            if a = a' ∧ β = β' then 0
            else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
                  Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card := by
      have hstep : ∀ x ∈ idxSet,
          ∑ y ∈ idxSet.erase x, (fam x ∩ fam y).card =
          ∑ y ∈ idxSet, if x = y then 0 else (fam x ∩ fam y).card := by
        intro x hx
        rw [← Finset.add_sum_erase _ _ hx]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hne : x ≠ y := Ne.symm (Finset.ne_of_mem_erase hy)
        simp [hne]
      rw [Finset.sum_congr rfl hstep, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : ∀ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
          ∑ y ∈ idxSet, (if (⟨a, β⟩ : (a : Fin p.k → E) × _) = y then 0
            else (fam ⟨a, β⟩ ∩ fam y).card) =
          ∑ a' ∈ Δa, ∑ β' ∈ (iteratedPDeriv (nwDerivIdx hkd a') (nwPoly K ι p.e)).support,
            if a = a' ∧ β = β' then 0
            else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
                  Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card := by
        intro β _
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun β' _ => ?_
        by_cases h : a = a' ∧ β = β'
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : (⟨a, β⟩ : (a : Fin p.k → E) × ((Fin p.d × E) →₀ ℕ)) ≠ ⟨a', β'⟩ := by
            intro heq
            exact h ⟨congrArg Sigma.fst heq, eq_of_heq (Sigma.mk.inj heq).2⟩
          simp [h, hne, fam]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    dsimp only [S2]
    rw [hS2_eq, Nat.cast_sum]
    have hpair_le : ∀ a ∈ Δa, ∀ a' ∈ Δa,
        ((∑ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
          ∑ β' ∈ (iteratedPDeriv (nwDerivIdx hkd a') (nwPoly K ι p.e)).support,
            if a = a' ∧ β = β' then 0
            else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
                  Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card : ℕ) : ℝ) ≤
        Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) * (p.slack ^ 2 / targetΔ) *
          ((n.choose p.l : ℕ) : ℝ) := by
      intro a _ a' _
      have h1 := nw_T3_pair_bound (K := K) p ω hmE ι a a'
      refine h1.trans ?_
      have hratio : ((p.m : ℝ) ^ (p.e - p.k) / (2 : ℝ) ^ (p.d - p.k)) ^ 2 ≤
          p.slack ^ 2 / targetΔ := by
        have hstep : (p.m : ℝ) ^ (p.e - p.k) / (2 : ℝ) ^ (p.d - p.k) ≤
            p.slack / (1 + p.eps) ^ (p.d - p.k) := by
          have hhi := p.hgold2_hi
          rw [div_pow] at hhi
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_right hhi
            (show 0 ≤ (1 + p.eps) ^ (p.d - p.k) by positivity)
          rwa [mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
        calc ((p.m : ℝ) ^ (p.e - p.k) / (2 : ℝ) ^ (p.d - p.k)) ^ 2
            ≤ (p.slack / (1 + p.eps) ^ (p.d - p.k)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hstep 2
          _ = p.slack ^ 2 / targetΔ := by
              rw [div_pow, ← pow_mul, mul_comm (p.d - p.k) 2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le) hchoose_pos.le
    calc ∑ a ∈ Δa, ((∑ a' ∈ Δa,
            ∑ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
            ∑ β' ∈ (iteratedPDeriv (nwDerivIdx hkd a') (nwPoly K ι p.e)).support,
              if a = a' ∧ β = β' then 0
              else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
                    Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card : ℕ) : ℝ)
        = ∑ a ∈ Δa, ∑ a' ∈ Δa,
            ((∑ β ∈ (iteratedPDeriv (nwDerivIdx hkd a) (nwPoly K ι p.e)).support,
              ∑ β' ∈ (iteratedPDeriv (nwDerivIdx hkd a') (nwPoly K ι p.e)).support,
                if a = a' ∧ β = β' then 0
                else (Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a) β ∩
                      Aset ω (nwPoly K ι p.e) p.l (nwDerivIdx hkd a') β').card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Nat.cast_sum]
      _ ≤ ∑ _a ∈ Δa, ∑ _a' ∈ Δa,
            Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) * (p.slack ^ 2 / targetΔ) *
              ((n.choose p.l : ℕ) : ℝ) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => hpair_le a ha a' ha'
      _ = (NΔ : ℝ) * ((NΔ : ℝ) / targetΔ) * p.slack ^ 2 *
            Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) * ((n.choose p.l : ℕ) : ℝ) := by
          simp only [Finset.sum_const, hΔa_card, nsmul_eq_mul]; ring
      _ ≤ (NΔ : ℝ) * 1 * p.slack ^ 2 *
            Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) * ((n.choose p.l : ℕ) : ℝ) := by
          have hle1 : (NΔ : ℝ) / targetΔ ≤ 1 := (div_le_one (by positivity)).mpr hNΔ_le_target
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)) (by positivity))
              (Real.exp_pos _).le) hchoose_pos.le
      _ = (NΔ : ℝ) * p.slack ^ 2 * Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) *
            ((n.choose p.l : ℕ) : ℝ) := by ring
  -- Step 4: Combine `S1`, `S2` via `sq_div_add_le_card_biUnion`.
  have hS1_pos : 0 < S1 := lt_of_lt_of_le (by
    have : (0 : ℝ) < (NΔ : ℝ) := by exact_mod_cast (show 0 < NΔ by omega)
    positivity) hS1_ge
  have hS2_le_S1 : S2 ≤ 2 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4 * S1 := by
    have hexp19 : Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) / Real.exp 13 =
        Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc S2 ≤ (NΔ : ℝ) * p.slack ^ 2 * Real.exp (6 + 2 * (p.d : ℝ) * p.eps ^ 2) *
              ((n.choose p.l : ℕ) : ℝ) := hS2_le
      _ = 2 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4 *
            ((NΔ : ℝ) * ((n.choose p.l : ℕ) : ℝ) / (2 * Real.exp 13 * p.slack ^ 2)) := by
          rw [← hexp19]; field_simp
      _ ≤ 2 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4 * S1 :=
          mul_le_mul_of_nonneg_left hS1_ge (by positivity)
  have hS_den : S1 + S2 ≤ 4 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4 * S1 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4 := by
      have : (1 : ℝ) ≤ Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) :=
        Real.one_le_exp (by positivity)
      have : (1 : ℝ) ≤ p.slack ^ 4 := one_le_pow₀ hslack_ge1
      nlinarith
    nlinarith
  have hcs_main := sq_div_add_le_card_biUnion idxSet fam hS1_pos
  have hbi_le_psd : (idxSet.biUnion fam).card ≤
      projectedShiftedPartialsMeasure p.k p.l (nwPoly K ι p.e) := by
    have hsub : idxSet.biUnion fam ⊆
        (Δa.image (nwDerivIdx hkd)).biUnion fun αd =>
          (iteratedPDeriv αd (nwPoly K ι p.e)).support.biUnion fun β =>
            Aset ω (nwPoly K ι p.e) p.l αd β := by
      intro γ hγ
      obtain ⟨⟨a, β⟩, hx, hγx⟩ := Finset.mem_biUnion.mp hγ
      rw [Finset.mem_sigma] at hx
      exact Finset.mem_biUnion.mpr ⟨nwDerivIdx hkd a, Finset.mem_image_of_mem _ hx.1,
        Finset.mem_biUnion.mpr ⟨β, hx.2, hγx⟩⟩
    exact (Finset.card_le_card hsub).trans
      (card_biUnion_Aset_le_projectedShiftedPartialsMeasure ω p.l (nwPoly K ι p.e)
        (Δa.image (nwDerivIdx hkd)))
  have hmain_vs_l : targetΔ * ((n.choose p.l : ℕ) : ℝ) /
        (16 * Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
      (projectedShiftedPartialsMeasure p.k p.l (nwPoly K ι p.e) : ℝ) := by
    have hden_pos : 0 < S1 + S2 := by have : (0 : ℝ) ≤ S2 := Nat.cast_nonneg _; linarith
    have h1 : S1 / (4 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4) ≤
        S1 ^ 2 / (S1 + S2) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
    have h2 : (NΔ : ℝ) * ((n.choose p.l : ℕ) : ℝ) /
          (8 * Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
        S1 / (4 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4) := by
      have hexp32 : Real.exp 13 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) =
          Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      have hdiv := div_le_div_of_nonneg_right hS1_ge
        (show 0 ≤ 4 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4 by positivity)
      refine le_trans ?_ hdiv
      rw [div_div]
      refine le_of_eq ?_
      congr 1
      calc 8 * Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6
          = 8 * (Real.exp 13 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2)) * p.slack ^ 6 := by
            rw [hexp32]
        _ = 2 * Real.exp 13 * p.slack ^ 2 *
              (4 * Real.exp (19 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 4) := by ring
    have h3 : targetΔ * ((n.choose p.l : ℕ) : ℝ) /
          (16 * Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
        (NΔ : ℝ) * ((n.choose p.l : ℕ) : ℝ) /
          (8 * Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hNΔ_ge_half
        (show 0 ≤ ((n.choose p.l : ℕ) : ℝ) *
          (16 * Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) by positivity)
      linarith
    exact ((h3.trans h2).trans h1).trans (hcs_main.trans (by exact_mod_cast hbi_le_psd))
  -- Step 5: Bound `choose n (l + d - k)` by `exp (4 + 2 * d * ε^2) * targetΔ * choose n l`.
  have hconv : ((n.choose (p.l + (p.d - p.k)) : ℕ) : ℝ) ≤
      Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * targetΔ * ((n.choose p.l : ℕ) : ℝ) := by
    have hbb := (goldilocks_binom_bounds p (a := 0) (b := -((p.d - p.k : ℕ) : ℤ))
      (by omega) (by omega) (by omega)).2
    have hn' : ((n : ℤ) - 0).toNat = n := by omega
    have hl' : ((p.l : ℤ) - -((p.d - p.k : ℕ) : ℤ)).toNat = p.l + (p.d - p.k) := by omega
    rw [hn', hl'] at hbb
    have hna : (-((p.d - p.k : ℕ) : ℤ)).natAbs ≤ p.d := by simp
    have herr : Real.exp (4 + 2 * ((-((p.d - p.k : ℕ) : ℤ)).natAbs : ℝ) * p.eps ^ 2) ≤
        Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) :=
      Real.exp_le_exp.mpr (by
        have : ((-((p.d - p.k : ℕ) : ℤ)).natAbs : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast hna
        nlinarith [sq_nonneg p.eps])
    have hpow : (2 : ℝ) ^ (-(0 : ℤ)) * (1 + p.eps) ^ ((0 : ℤ) - 2 * -((p.d - p.k : ℕ) : ℤ)) =
        targetΔ := by
      have hexp : (0 : ℤ) - 2 * -((p.d - p.k : ℕ) : ℤ) = ((2 * (p.d - p.k) : ℕ) : ℤ) := by
        push_cast; ring
      rw [neg_zero, zpow_zero, one_mul, hexp, zpow_natCast]
    rw [hpow] at hbb
    exact hbb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right herr (by positivity)) hchoose_pos.le)
  have hexp36 : Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) *
      Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) =
      Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((n.choose (p.l + (p.d - p.k)) : ℕ) : ℝ) /
        (16 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6)
      ≤ (Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * targetΔ * ((n.choose p.l : ℕ) : ℝ)) /
          (16 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) :=
        div_le_div_of_nonneg_right hconv (by positivity)
    _ = targetΔ * ((n.choose p.l : ℕ) : ℝ) /
          (16 * Real.exp (32 + 2 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) := by
        rw [← hexp36]; field_simp
    _ ≤ (projectedShiftedPartialsMeasure p.k p.l (nwPoly K ι p.e) : ℝ) := hmain_vs_l

/-- **Lemma 5.3** (`main.tex:479-489`, coefficient matrix rank): for any translate `center`,
`rank (C_{k,ℓ}(NW_{d,m,e})) ≥ choose n (l + d - k) / (16 * exp(36 + 4 * d * ε^2) * slack^6)`. -/
theorem rank_coeffMatrix_nw_ge [Field K] [Field E] [Fintype E]
    (p : GoldilocksParams) (hmE : Fintype.card E = p.m) (ι : Fin p.d ↪ E)
    (center : (Fin p.d × E) → K) :
    let n := p.m * p.d
    ((n.choose (p.l + (p.d - p.k)) : ℕ) : ℝ) /
        (16 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
      ((coeffMatrix p.k p.l (p.l + (p.d - p.k)) center (nwPoly K ι p.e)).rank : ℝ) := by
  refine (projectedShiftedPartials_nw_ge (K := K) p hmE ι).trans ?_
  exact_mod_cast projectedShiftedPartialsMeasure_le_rank_coeffMatrix center
    (isHomogeneous_nwPoly K ι p.e)

/-- **Lemma 5.8** (`main.tex:553-560`) and **Lemma 5.9** (`main.tex:579-585`): for any finite
field `K`, any bad set `E_bad` of size at most `δ * |K^n|` where
`δ * (n + 1) ≤ 1 / (32 * exp(36 + 4 * d * ε^2) * slack^6)`, and `2 * (l + (d - k)) ≤ n`,
there exist a translate `center` and a set `S ⊆ (center + H_{≤ l+d-k}) \ E_bad` such that
`rank (Λ(NW)) = Γ_{k,ℓ,S}(NW) ≥ choose n (l + d - k) / (32 * exp(36 + 4 * d * ε^2) * slack^6)`.
-/
theorem exists_subset_evalShiftedPartialMeasure_nw_ge [Field K] [Fintype K] [Field E] [Fintype E]
    [DecidableEq E] (p : GoldilocksParams) (hmE : Fintype.card E = p.m)
    (ι : Fin p.d ↪ E) (E_bad : Finset ((Fin p.d × E) → K)) {δ : ℝ}
    (hE : (E_bad.card : ℝ) ≤ δ * (Fintype.card ((Fin p.d × E) → K) : ℝ))
    (hδ_nn : 0 ≤ δ)
    (ht_half : 2 * (p.l + (p.d - p.k)) ≤ p.m * p.d)
    (hδ_small : δ * ((p.m * p.d + 1 : ℕ) : ℝ) ≤
      1 / (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6)) :
    let n := p.m * p.d
    let t := p.l + (p.d - p.k)
    ∃ (center : (Fin p.d × E) → K) (S : Finset ((Fin p.d × E) → K)),
      (∀ a ∈ S, InCubeTranslate center a) ∧
      Disjoint S E_bad ∧
      ((n.choose t : ℕ) : ℝ) /
          (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
        ((evalLambdaMatrix p.k p.l S (nwPoly K ι p.e)).rank : ℝ) ∧
      ((n.choose t : ℕ) : ℝ) /
          (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
        (evalShiftedPartialMeasure p.k p.l S (nwPoly K ι p.e) : ℝ) := by
  classical
  intro n t
  have hn_card : Fintype.card (Fin p.d × E) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, hmE, mul_comm]
  obtain ⟨center, S, hSH, hdisj, hrank_V⟩ := exists_subset_rank_evalMatrix_ge E_bad hE t
  have hScube : ∀ a ∈ S, InCubeTranslate center a := fun a ha =>
    mem_cubeTranslate_of_mem_translate_hammingBall (hSH ha)
  have hfac := evalLambdaMatrix_eq_coeffMatrix_mul_evalMatrix (c := center) (S := S)
    (k := p.k) (l := p.l) (isHomogeneous_nwPoly K ι p.e) hScube
  have hsylv := rank_mul_ge (coeffMatrix p.k p.l t center (nwPoly K ι p.e)) (evalMatrix t S)
  rw [← hfac, Fintype.card_coe] at hsylv
  have hrank_C := rank_coeffMatrix_nw_ge (K := K) p hmE ι center
  have hcard_M : ((multilinSetsLe (Fin p.d × E) t).card : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * ((n.choose t : ℕ) : ℝ) := by
    have hnat : (multilinSetsLe (Fin p.d × E) t).card ≤ (n + 1) * n.choose t := by
      rw [card_multilinSetsLe, hn_card]
      exact (sum_choose_le_mul_choose ht_half).trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast hnat
  have hsylvR : ((coeffMatrix p.k p.l t center (nwPoly K ι p.e)).rank : ℝ) +
      ((evalMatrix t S).rank : ℝ) ≤
      ((evalLambdaMatrix p.k p.l S (nwPoly K ι p.e)).rank : ℝ) +
        ((multilinSetsLe (Fin p.d × E) t).card : ℝ) := by exact_mod_cast hsylv
  set D_den : ℝ := 32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6
  have hD_pos : 0 < D_den := by have := p.hslack; positivity
  have hrank_Λ : ((n.choose t : ℕ) : ℝ) / D_den ≤
      ((evalLambdaMatrix p.k p.l S (nwPoly K ι p.e)).rank : ℝ) := by
    have hdiff : δ * ((multilinSetsLe (Fin p.d × E) t).card : ℝ) ≤
        ((n.choose t : ℕ) : ℝ) / D_den := by
      calc δ * ((multilinSetsLe (Fin p.d × E) t).card : ℝ)
          ≤ δ * (((n + 1 : ℕ) : ℝ) * ((n.choose t : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard_M hδ_nn
        _ = (δ * ((n + 1 : ℕ) : ℝ)) * ((n.choose t : ℕ) : ℝ) := by ring
        _ ≤ (1 / D_den) * ((n.choose t : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hδ_small (Nat.cast_nonneg _)
        _ = ((n.choose t : ℕ) : ℝ) / D_den := by ring
    have hC2 : 2 * (((n.choose t : ℕ) : ℝ) / D_den) ≤
        ((coeffMatrix p.k p.l t center (nwPoly K ι p.e)).rank : ℝ) := by
      have : 2 * (((n.choose t : ℕ) : ℝ) / D_den) =
          ((n.choose t : ℕ) : ℝ) /
            (16 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) := by
        dsimp only [D_den]; ring
      rw [this]
      exact hrank_C
    linarith
  refine ⟨center, S, hScube, hdisj, hrank_Λ, ?_⟩
  rwa [rank_evalLambdaMatrix_eq_measure] at hrank_Λ

end QuantitativeNW

end Papers.arxiv_1507_00177
