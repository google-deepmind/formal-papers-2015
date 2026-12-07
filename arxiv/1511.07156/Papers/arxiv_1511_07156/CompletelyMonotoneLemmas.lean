module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Mehrez, "Logarithmically completely
   monotontic functions related the $q-$gamma and the $q-$digamma functions with applications",
   arXiv:1511.07156, https://arxiv.org/abs/1511.07156. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Completely Monotonic and Logarithmically Completely Monotonic Functions

This module formalizes the monotonicity definitions and foundational analytic lemmas from
Sections 1 and 2 of Khaled Mehrez, *"Logarithmically completely monotontic functions related the
$q-$gamma and the $q-$digamma functions with applications"* (`arXiv:1511.07156v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1511_07156.completelyMonotoneOn_open_iff`,
  `Papers.arxiv_1511_07156.completelyMonotoneOn_Ioi_iff_isCompletelyMonotoneOnIoi`:
  open-set characterization of `TauCeti.CompletelyMonotoneOn` via ordinary iterated derivatives and
  its equivalence with `TauCeti.IsCompletelyMonotoneOnIoi` on `(0, ∞)`.
- `Papers.arxiv_1511_07156.StrictlyCompletelyMonotoneOn`: strict complete monotonicity on a set,
  together with `strictlyCompletelyMonotoneOn_def`, `strictlyCompletelyMonotoneOn_iff`,
  positivity, strict antitonicity, strict convexity, congruence, and embedding into
  `TauCeti.CompletelyMonotoneOn`.
- `Papers.arxiv_1511_07156.LogCompletelyMonotoneOn`: logarithmic complete monotonicity on a set,
  together with `logCompletelyMonotoneOn_def`, `logCompletelyMonotoneOn_iff`,
  `logCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_deriv_log`,
  `LogCompletelyMonotoneOn.of_contDiffOn_log`, multiplicative log-convexity
  `LogCompletelyMonotoneOn.rpow_mul_rpow_ge`, Berg's theorem
  `LogCompletelyMonotoneOn.completelyMonotoneOn`, and algebraic closure helpers.
- `Papers.arxiv_1511_07156.contDiffOn_digamma_Ioi`,
  `Papers.arxiv_1511_07156.hasSum_iteratedDeriv_digamma_of_pos`,
  `Papers.arxiv_1511_07156.neg_one_pow_mul_iteratedDeriv_digamma_pos`,
  `Papers.arxiv_1511_07156.strictMonoOn_digamma_Ioi`,
  `Papers.arxiv_1511_07156.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi`,
  `Papers.arxiv_1511_07156.neg_one_pow_mul_iteratedDeriv_digamma_eq_integral`:
  smoothness, Hurwitz partial-fraction series, strict sign alternation, strict monotonicity, and
  Laplace integral representation for `Real.digamma` and its iterated derivatives on `(0, ∞)`.
- `Papers.arxiv_1511_07156.strictAntiOn_pow_mul_abs_polygamma`,
  `Papers.arxiv_1511_07156.antitoneOn_rpow_mul_abs_polygamma_iff`: Alzer's sharp monotonicity
  characterization for $x \mapsto x^c |\psi^{(n)}(x)|$ on $(0, \infty)$.
- `Papers.arxiv_1511_07156.monotoneOn_div_sub_endpoints_of_deriv_div`,
  `Papers.arxiv_1511_07156.antitoneOn_div_sub_endpoints_of_deriv_div`: two-endpoint monotone
  l'Hôpital rules on `(a, b)`.
- `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_one_div_of_completelyMonotoneOn_deriv`,
  `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_one_div_Ioi`: logarithmic complete
  monotonicity of $1 / f$ when $f > 0$ and $f'$ is completely monotonic.
- `Papers.arxiv_1511_07156.kimberling_mul_le`,
  `Papers.arxiv_1511_07156.kimberling_log_superadditive`: Kimberling's super-multiplicativity and
  logarithmic super-additivity inequalities for completely monotonic functions mapping $(0, \infty)$
  into $(0, 1)$.
- `Papers.arxiv_1511_07156.strictlyCompletelyMonotoneOn_exp_neg_Ioi`,
  `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_exp_neg_Ioi`,
  `Papers.arxiv_1511_07156.exp_neg_mul_le_exp_neg_add`: non-vacuity benchmark on
  $x \mapsto \mathrm{e}^{-x}$.

## Source correspondence

* Section 1 (`main.tex`, `arXiv:1511.07156v2`, lines 115–129, 544):
  - Complete monotonicity, Eq. (7) (lines 115–117):
    `completelyMonotoneOn_open_iff`, `completelyMonotoneOn_Ioi_iff_isCompletelyMonotoneOnIoi`.
  - Strict complete monotonicity (line 120):
    `StrictlyCompletelyMonotoneOn`, `strictlyCompletelyMonotoneOn_def`,
    `strictlyCompletelyMonotoneOn_iff`, `StrictlyCompletelyMonotoneOn.completelyMonotoneOn`,
    `StrictlyCompletelyMonotoneOn.strictAntiOn`, `StrictlyCompletelyMonotoneOn.strictConvexOn`.
  - Logarithmic complete monotonicity and log-convexity (lines 122–129):
    `LogCompletelyMonotoneOn`, `logCompletelyMonotoneOn_def`, `logCompletelyMonotoneOn_iff`,
    `logCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_deriv_log`,
    `LogCompletelyMonotoneOn.of_contDiffOn_log`, `LogCompletelyMonotoneOn.convexOn_log`,
    `LogCompletelyMonotoneOn.rpow_mul_rpow_ge`.
  - Berg's theorem that every logarithmically completely monotonic function is completely monotonic
    (line 544): `LogCompletelyMonotoneOn.completelyMonotoneOn`.
* Section 2 (`main.tex`, `arXiv:1511.07156v2`, lines 150–179):
  - Lemma 1 (line 150): `strictAntiOn_pow_mul_abs_polygamma`,
    `antitoneOn_rpow_mul_abs_polygamma_iff`.
  - Lemma 2 (lines 154–161): `monotoneOn_div_sub_endpoints_of_deriv_div`,
    `antitoneOn_div_sub_endpoints_of_deriv_div`.
  - Lemma 4 (lines 170–172):
    `logCompletelyMonotoneOn_one_div_of_completelyMonotoneOn_deriv`,
    `logCompletelyMonotoneOn_one_div_Ioi`.
  - Lemma 5 (lines 176–179): `kimberling_mul_le`,
    `kimberling_log_superadditive`.

## Formalization notes

None in the definitions and lemmas formalized in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Nat Topology

namespace Papers.arxiv_1511_07156

/-! ### Section 1: Complete, Strict Complete, and Logarithmic Complete Monotonicity -/

/-- On an open set `I ⊆ ℝ`, `TauCeti.CompletelyMonotoneOn f I` is equivalent to `C^∞` smoothness
on `I` together with `0 ≤ (-1)^n * iteratedDeriv n f x` for all `n : ℕ` and `x ∈ I`. -/
theorem completelyMonotoneOn_open_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) :
    TauCeti.CompletelyMonotoneOn f I ↔
      ContDiffOn ℝ ∞ f I ∧ ∀ n : ℕ, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f x := by
  rw [TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg hI.uniqueDiffOn]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ forall₂_congr fun x hx ↦ ?_
  rw [iteratedDerivWithin_of_isOpen hI hx]

/-- On `(0, ∞)`, `TauCeti.CompletelyMonotoneOn f (Set.Ioi 0)` agrees with
`TauCeti.IsCompletelyMonotoneOnIoi f`. -/
theorem completelyMonotoneOn_Ioi_iff_isCompletelyMonotoneOnIoi {f : ℝ → ℝ} :
    TauCeti.CompletelyMonotoneOn f (Set.Ioi 0) ↔ TauCeti.IsCompletelyMonotoneOnIoi f :=
  TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.symm

private theorem completelyMonotoneOn_mul_open {f g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : TauCeti.CompletelyMonotoneOn f I) (hg : TauCeti.CompletelyMonotoneOn g I) :
    TauCeti.CompletelyMonotoneOn (fun x ↦ f x * g x) I := by
  rw [completelyMonotoneOn_open_iff hI] at hf hg ⊢
  refine ⟨hf.1.mul hg.1, fun n x hx ↦ ?_⟩
  have hfn : ContDiffAt ℝ (n : WithTop ℕ∞) f x :=
    (hf.1.contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hgn : ContDiffAt ℝ (n : WithTop ℕ∞) g x :=
    (hg.1.contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  change 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (f * g) x
  rw [iteratedDeriv_mul hfn hgn, Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e1 := hf.2 i x hx
  have e2 := hg.2 (n - i) x hx
  have hsign : (-1 : ℝ) ^ n = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  have hterm : (-1 : ℝ) ^ n * ((n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x) =
      (n.choose i : ℝ) * ((-1 : ℝ) ^ i * iteratedDeriv i f x) *
        ((-1 : ℝ) ^ (n - i) * iteratedDeriv (n - i) g x) := by
    rw [hsign]; ring
  rw [hterm]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) e1) e2

/-- A function `f : ℝ → ℝ` is **strictly completely monotonic** on `I : Set ℝ` if it is `C^∞` on
`I` and `0 < (-1)^n * iteratedDeriv n f x` holds for every `n : ℕ` and `x ∈ I`. -/
def StrictlyCompletelyMonotoneOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ f I ∧ ∀ n : ℕ, ∀ x ∈ I, 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x

/-- Definitional unfolding of `StrictlyCompletelyMonotoneOn`. -/
theorem strictlyCompletelyMonotoneOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    StrictlyCompletelyMonotoneOn f I =
      (ContDiffOn ℝ ∞ f I ∧ ∀ n : ℕ, ∀ x ∈ I, 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x) := by
  rw [StrictlyCompletelyMonotoneOn]

/-- Logical equivalence unfolding `StrictlyCompletelyMonotoneOn`. -/
@[simp, grind =]
theorem strictlyCompletelyMonotoneOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    StrictlyCompletelyMonotoneOn f I ↔
      ContDiffOn ℝ ∞ f I ∧ ∀ n : ℕ, ∀ x ∈ I, 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x := by
  rw [StrictlyCompletelyMonotoneOn]

namespace StrictlyCompletelyMonotoneOn

variable {f g : ℝ → ℝ} {I : Set ℝ}

/-- A strictly completely monotonic function on `I` is `C^∞` on `I`. -/
theorem contDiffOn (hf : StrictlyCompletelyMonotoneOn f I) : ContDiffOn ℝ ∞ f I :=
  hf.1

/-- Strict alternating-derivative positivity `0 < (-1)^n * iteratedDeriv n f x` on `I`. -/
theorem neg_one_pow_mul_iteratedDeriv_pos (hf : StrictlyCompletelyMonotoneOn f I) (n : ℕ)
    {x : ℝ} (hx : x ∈ I) : 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x :=
  hf.2 n x hx

/-- On an open set `I`, every strictly completely monotonic function is completely monotonic. -/
theorem completelyMonotoneOn (hI : IsOpen I) (hf : StrictlyCompletelyMonotoneOn f I) :
    TauCeti.CompletelyMonotoneOn f I :=
  (completelyMonotoneOn_open_iff hI).mpr
    ⟨hf.contDiffOn, fun n _ hx ↦ (hf.neg_one_pow_mul_iteratedDeriv_pos n hx).le⟩

/-- A strictly completely monotonic function is strictly positive at every point of `I`. -/
theorem pos (hf : StrictlyCompletelyMonotoneOn f I) {x : ℝ} (hx : x ∈ I) : 0 < f x := by
  simpa [iteratedDeriv_zero] using hf.neg_one_pow_mul_iteratedDeriv_pos 0 hx

/-- The first derivative of a strictly completely monotonic function is strictly negative on `I`. -/
theorem deriv_neg (hf : StrictlyCompletelyMonotoneOn f I) {x : ℝ} (hx : x ∈ I) : deriv f x < 0 := by
  have h := hf.neg_one_pow_mul_iteratedDeriv_pos 1 hx
  rw [pow_one, iteratedDeriv_one] at h
  linarith

/-- On an open convex set `I`, a strictly completely monotonic function is strictly decreasing. -/
theorem strictAntiOn (_hI : IsOpen I) (hc : Convex ℝ I) (hf : StrictlyCompletelyMonotoneOn f I) :
    StrictAntiOn f I :=
  strictAntiOn_of_deriv_neg hc hf.contDiffOn.continuousOn fun _ hx ↦
    hf.deriv_neg (interior_subset hx)

/-- On an open convex set `I`, a strictly completely monotonic function is strictly convex. -/
theorem strictConvexOn (_hI : IsOpen I) (hc : Convex ℝ I) (hf : StrictlyCompletelyMonotoneOn f I) :
    StrictConvexOn ℝ I f := by
  refine strictConvexOn_of_deriv2_pos' hc hf.contDiffOn.continuousOn fun x hx ↦ ?_
  simpa [iteratedDeriv_eq_iterate] using hf.neg_one_pow_mul_iteratedDeriv_pos 2 hx

/-- On an open set `I`, strict complete monotonicity depends only on the values of the function on
`I`. -/
theorem congr (hI : IsOpen I) (hf : StrictlyCompletelyMonotoneOn f I) (hfg : Set.EqOn g f I) :
    StrictlyCompletelyMonotoneOn g I := by
  refine ⟨hf.contDiffOn.congr hfg, fun n x hx ↦ ?_⟩
  rw [(hfg.eventuallyEq_of_mem (hI.mem_nhds hx)).iteratedDeriv_eq n]
  exact hf.neg_one_pow_mul_iteratedDeriv_pos n hx

end StrictlyCompletelyMonotoneOn

/-- A function `f : ℝ → ℝ` is **logarithmically completely monotonic** on `I : Set ℝ` if `f` is
strictly positive and `C^∞` on `I` and `0 ≤ (-1)^n * iteratedDeriv n (log ∘ f) x` holds for all
integers `n ≥ 1` and `x ∈ I`. -/
def LogCompletelyMonotoneOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 < f x) ∧ ContDiffOn ℝ ∞ f I ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (f t)) x

/-- Definitional unfolding of `LogCompletelyMonotoneOn`. -/
theorem logCompletelyMonotoneOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    LogCompletelyMonotoneOn f I =
      ((∀ x ∈ I, 0 < f x) ∧ ContDiffOn ℝ ∞ f I ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ I,
          0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (f t)) x) := by
  rw [LogCompletelyMonotoneOn]

/-- Logical equivalence unfolding `LogCompletelyMonotoneOn`. -/
@[simp, grind =]
theorem logCompletelyMonotoneOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    LogCompletelyMonotoneOn f I ↔
      (∀ x ∈ I, 0 < f x) ∧ ContDiffOn ℝ ∞ f I ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ I,
          0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (f t)) x := by
  rw [LogCompletelyMonotoneOn]

private theorem iteratedDeriv_iteratedDeriv_apply (g : ℝ → ℝ) (m k : ℕ) (x : ℝ) :
    iteratedDeriv m (iteratedDeriv k g) x = iteratedDeriv (m + k) g x := by
  simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

namespace LogCompletelyMonotoneOn

variable {f g : ℝ → ℝ} {I J : Set ℝ}

/-- A logarithmically completely monotonic function is strictly positive on `I`. -/
theorem pos (hf : LogCompletelyMonotoneOn f I) {x : ℝ} (hx : x ∈ I) : 0 < f x :=
  hf.1 x hx

/-- A logarithmically completely monotonic function is `C^∞` on `I`. -/
theorem contDiffOn (hf : LogCompletelyMonotoneOn f I) : ContDiffOn ℝ ∞ f I :=
  hf.2.1

/-- Alternating-sign inequality `0 ≤ (-1)^n * iteratedDeriv n (log ∘ f) x` for `n ≥ 1` and
`x ∈ I`. -/
theorem neg_one_pow_mul_iteratedDeriv_log_nonneg (hf : LogCompletelyMonotoneOn f I) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (f t)) x :=
  hf.2.2 n hn x hx

/-- For a logarithmically completely monotonic function on an open set `I`, `x ↦ log (f x)` is
`C^∞` on `I`. -/
theorem contDiffOn_log (_hI : IsOpen I) (hf : LogCompletelyMonotoneOn f I) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.log (f x)) I :=
  hf.contDiffOn.log fun _ hx ↦ (hf.pos hx).ne'

/-- Constructor for `LogCompletelyMonotoneOn` from positivity and smoothness of `log ∘ f`,
recovering `ContDiffOn ℝ ∞ f I` via `f x = exp (log (f x))` on `I`. -/
theorem of_contDiffOn_log (_hI : IsOpen I) (hpos : ∀ x ∈ I, 0 < f x)
    (hlog : ContDiffOn ℝ ∞ (fun t ↦ Real.log (f t)) I)
    (hsign : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ I,
      0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (f t)) x) :
    LogCompletelyMonotoneOn f I := by
  have hf_smooth : ContDiffOn ℝ ∞ f I :=
    hlog.exp.congr fun x hx ↦ (Real.exp_log (hpos x hx)).symm
  exact ⟨hpos, hf_smooth, hsign⟩

end LogCompletelyMonotoneOn

/-- On an open set `I`, `f` is logarithmically completely monotonic if and only if `f` is strictly
positive and `C^∞` on `I` and `x ↦ -deriv (log ∘ f) x` is completely monotonic on `I`. -/
theorem logCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_deriv_log {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) :
    LogCompletelyMonotoneOn f I ↔
      (∀ x ∈ I, 0 < f x) ∧ ContDiffOn ℝ ∞ f I ∧
        TauCeti.CompletelyMonotoneOn (fun x ↦ -deriv (fun t ↦ Real.log (f t)) x) I := by
  rw [logCompletelyMonotoneOn_iff, completelyMonotoneOn_open_iff hI]
  refine and_congr_right fun hpos ↦ and_congr_right fun hf ↦ ?_
  have hlog : ContDiffOn ℝ ∞ (fun t ↦ Real.log (f t)) I :=
    hf.log fun _ hx ↦ (hpos _ hx).ne'
  have hderiv : ContDiffOn ℝ ∞ (fun x ↦ -deriv (fun t ↦ Real.log (f t)) x) I :=
    (hlog.deriv_of_isOpen hI (by simp)).neg
  have hstep (m : ℕ) (x : ℝ) :
      (-1 : ℝ) ^ m * iteratedDeriv m (fun y ↦ -deriv (fun t ↦ Real.log (f t)) y) x =
        (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) (fun t ↦ Real.log (f t)) x := by
    have hneg : (fun y ↦ -deriv (fun t ↦ Real.log (f t)) y) =
        fun y ↦ (-1 : ℝ) * iteratedDeriv 1 (fun t ↦ Real.log (f t)) y := by
      ext y; simp [iteratedDeriv_one]
    rw [hneg, iteratedDeriv_const_mul_field, iteratedDeriv_iteratedDeriv_apply, pow_succ]
    ring
  constructor
  · intro hsign
    refine ⟨hderiv, fun m x hx ↦ ?_⟩
    rw [hstep m x]
    exact hsign (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) x hx
  · rintro ⟨_, hcm⟩ n hn x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← hstep m x]
    exact hcm m x hx

namespace LogCompletelyMonotoneOn

variable {f g : ℝ → ℝ} {I J : Set ℝ}

/-- On an open set `I`, logarithmic complete monotonicity depends only on the values of the
function on `I`. -/
theorem congr (hI : IsOpen I) (hf : LogCompletelyMonotoneOn f I) (hfg : Set.EqOn g f I) :
    LogCompletelyMonotoneOn g I := by
  refine ⟨fun x hx ↦ hfg hx ▸ hf.pos hx, hf.contDiffOn.congr hfg, fun n hn x hx ↦ ?_⟩
  have hev : (fun t ↦ Real.log (g t)) =ᶠ[𝓝 x] fun t ↦ Real.log (f t) := by
    filter_upwards [hI.mem_nhds hx] with t ht
    rw [hfg ht]
  rw [hev.iteratedDeriv_eq n]
  exact hf.neg_one_pow_mul_iteratedDeriv_log_nonneg hn hx

/-- Logarithmic complete monotonicity is preserved under restriction to a subset `J ⊆ I`. -/
theorem mono (hf : LogCompletelyMonotoneOn f I) (hJI : J ⊆ I) : LogCompletelyMonotoneOn f J :=
  ⟨fun _ hx ↦ hf.pos (hJI hx), hf.contDiffOn.mono hJI,
    fun _ hn _ hx ↦ hf.neg_one_pow_mul_iteratedDeriv_log_nonneg hn (hJI hx)⟩

/-- On an open set `I`, the logarithmic derivative `deriv (log ∘ f)` is nonpositive on `I`. -/
theorem deriv_log_nonpos (_hI : IsOpen I) (hf : LogCompletelyMonotoneOn f I) {x : ℝ} (hx : x ∈ I) :
    deriv (fun t ↦ Real.log (f t)) x ≤ 0 := by
  have h := hf.neg_one_pow_mul_iteratedDeriv_log_nonneg (le_refl 1) hx
  rw [pow_one, iteratedDeriv_one] at h
  linarith

/-- On an open set `I`, the second derivative `deriv^[2] (log ∘ f)` is nonnegative on `I`. -/
theorem deriv2_log_nonneg (_hI : IsOpen I) (hf : LogCompletelyMonotoneOn f I) {x : ℝ}
    (hx : x ∈ I) :
    0 ≤ (deriv^[2] (fun t ↦ Real.log (f t))) x := by
  simpa [iteratedDeriv_eq_iterate] using
    hf.neg_one_pow_mul_iteratedDeriv_log_nonneg (by omega : 1 ≤ 2) hx

/-- On an open convex set `I`, a logarithmically completely monotonic function is nonincreasing. -/
theorem antitoneOn (hI : IsOpen I) (hc : Convex ℝ I) (hf : LogCompletelyMonotoneOn f I) :
    AntitoneOn f I := by
  have hlog := hf.contDiffOn_log hI
  have hanti_log : AntitoneOn (fun t ↦ Real.log (f t)) I := by
    refine antitoneOn_of_deriv_nonpos hc hlog.continuousOn
      ((hlog.differentiableOn (by simp)).mono interior_subset) fun x hx ↦ ?_
    exact hf.deriv_log_nonpos hI (interior_subset hx)
  intro x hx y hy hxy
  exact (Real.log_le_log_iff (hf.pos hy) (hf.pos hx)).mp (hanti_log hx hy hxy)

/-- On an open convex set `I`, if `f` is logarithmically completely monotonic then `log ∘ f` is
convex on `I`. -/
theorem convexOn_log (hI : IsOpen I) (hc : Convex ℝ I) (hf : LogCompletelyMonotoneOn f I) :
    ConvexOn ℝ I (fun x ↦ Real.log (f x)) := by
  have hlog := hf.contDiffOn_log hI
  have hd1 : DifferentiableOn ℝ (fun x ↦ Real.log (f x)) I := hlog.differentiableOn (by simp)
  have hd2 : DifferentiableOn ℝ (deriv (fun x ↦ Real.log (f x))) I :=
    (hlog.deriv_of_isOpen (m := ∞) hI (by simp)).differentiableOn (by simp)
  exact convexOn_of_deriv2_nonneg' hc hd1 hd2 fun _ hx ↦ hf.deriv2_log_nonneg hI hx

/-- **Multiplicative log-convexity inequality**: if `f` is logarithmically completely monotonic on
an open convex set `I`, then `f (lam * x + (1 - lam) * y) ≤ f x ^ lam * f y ^ (1 - lam)` for all
`x, y ∈ I` and `lam ∈ [0, 1]`. -/
theorem rpow_mul_rpow_ge (hI : IsOpen I) (hc : Convex ℝ I) (hf : LogCompletelyMonotoneOn f I)
    {x y lam : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    f (lam * x + (1 - lam) * y) ≤ f x ^ lam * f y ^ (1 - lam) := by
  obtain ⟨h0, h1⟩ := hlam
  have hconv := (hf.convexOn_log hI hc).2 hx hy h0 (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul] at hconv
  have hmem : lam * x + (1 - lam) * y ∈ I := hc hx hy h0 (sub_nonneg.mpr h1) (by ring)
  have hpos_xy : 0 < f x ^ lam * f y ^ (1 - lam) :=
    mul_pos (Real.rpow_pos_of_pos (hf.pos hx) _) (Real.rpow_pos_of_pos (hf.pos hy) _)
  rw [← Real.log_le_log_iff (hf.pos hmem) hpos_xy,
    Real.log_mul (Real.rpow_pos_of_pos (hf.pos hx) _).ne'
      (Real.rpow_pos_of_pos (hf.pos hy) _).ne',
    Real.log_rpow (hf.pos hx), Real.log_rpow (hf.pos hy)]
  linarith

/-- **Berg's theorem**: every logarithmically completely monotonic function on an open set `I` is
completely monotonic on `I`. -/
theorem completelyMonotoneOn (hI : IsOpen I) (hf : LogCompletelyMonotoneOn f I) :
    TauCeti.CompletelyMonotoneOn f I := by
  have hcm_L : TauCeti.CompletelyMonotoneOn (fun x ↦ -deriv (fun t ↦ Real.log (f t)) x) I :=
    ((logCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_deriv_log hI).mp hf).2.2
  rw [completelyMonotoneOn_open_iff hI] at hcm_L ⊢
  let L : ℝ → ℝ := fun x ↦ -deriv (fun t ↦ Real.log (f t)) x
  have hL_smooth : ContDiffOn ℝ ∞ L I := hcm_L.1
  have hL_sign : ∀ k : ℕ, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k L x := hcm_L.2
  have hderiv_eq : ∀ t ∈ I, -deriv f t = f t * L t := by
    intro t ht
    have hft_diff : DifferentiableAt ℝ f t :=
      (hf.contDiffOn.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
    have hlog_deriv : HasDerivAt (fun u ↦ Real.log (f u)) (deriv f t / f t) t :=
      hft_diff.hasDerivAt.log (hf.pos ht).ne'
    dsimp [L]
    rw [hlog_deriv.deriv]
    field_simp [(hf.pos ht).ne']
  refine ⟨hf.contDiffOn, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · intro x hx
      simpa [iteratedDeriv_zero] using (hf.pos hx).le
    · intro x hx
      have hev : (fun t ↦ -deriv f t) =ᶠ[𝓝 x] (f * L) := by
        filter_upwards [hI.mem_nhds hx] with t ht
        exact hderiv_eq t ht
      have hneg_iter : (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) f x =
          (-1 : ℝ) ^ m * iteratedDeriv m (f * L) x := by
        have h1 : iteratedDeriv m (fun t ↦ -deriv f t) x = -iteratedDeriv (m + 1) f x := by
          have hfun : (fun t ↦ -deriv f t) = fun t ↦ (-1 : ℝ) * deriv f t := by ext t; ring
          rw [hfun, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
          ring
        rw [← hev.iteratedDeriv_eq m, h1, pow_succ]
        ring
      rw [hneg_iter]
      have hfm : ContDiffAt ℝ (m : WithTop ℕ∞) f x :=
        (hf.contDiffOn.contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      have hLm : ContDiffAt ℝ (m : WithTop ℕ∞) L x :=
        (hL_smooth.contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      rw [iteratedDeriv_mul hfm hLm, Finset.mul_sum]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_lt : i < m + 1 := Nat.lt_succ_of_le him
      have e1 : 0 ≤ (-1 : ℝ) ^ i * iteratedDeriv i f x := ih i hi_lt x hx
      have e2 : 0 ≤ (-1 : ℝ) ^ (m - i) * iteratedDeriv (m - i) L x := hL_sign (m - i) x hx
      have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_cancel' him]
      have hterm : (-1 : ℝ) ^ m *
            ((m.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (m - i) L x) =
          (m.choose i : ℝ) * ((-1 : ℝ) ^ i * iteratedDeriv i f x) *
            ((-1 : ℝ) ^ (m - i) * iteratedDeriv (m - i) L x) := by
        rw [hsign]; ring
      rw [hterm]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) e1) e2

/-- On an open set `I`, the pointwise product of two logarithmically completely monotonic functions
is logarithmically completely monotonic. -/
theorem mul (hI : IsOpen I) (hf : LogCompletelyMonotoneOn f I) (hg : LogCompletelyMonotoneOn g I) :
    LogCompletelyMonotoneOn (fun x ↦ f x * g x) I := by
  refine ⟨fun x hx ↦ mul_pos (hf.pos hx) (hg.pos hx), hf.contDiffOn.mul hg.contDiffOn,
    fun n hn x hx ↦ ?_⟩
  have hev : (fun t ↦ Real.log (f t * g t)) =ᶠ[𝓝 x]
      ((fun t ↦ Real.log (f t)) + fun t ↦ Real.log (g t)) := by
    filter_upwards [hI.mem_nhds hx] with t ht
    exact Real.log_mul (hf.pos ht).ne' (hg.pos ht).ne'
  have hfn : ContDiffAt ℝ (n : WithTop ℕ∞) (fun t ↦ Real.log (f t)) x :=
    ((hf.contDiffOn_log hI).contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hgn : ContDiffAt ℝ (n : WithTop ℕ∞) (fun t ↦ Real.log (g t)) x :=
    ((hg.contDiffOn_log hI).contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_add hfn hgn, mul_add]
  exact add_nonneg (hf.neg_one_pow_mul_iteratedDeriv_log_nonneg hn hx)
    (hg.neg_one_pow_mul_iteratedDeriv_log_nonneg hn hx)

/-- On an open set `I`, raising a logarithmically completely monotonic function to a nonnegative
real power `c ≥ 0` preserves logarithmic complete monotonicity. -/
theorem rpow_const (hI : IsOpen I) (hf : LogCompletelyMonotoneOn f I) {c : ℝ} (hc : 0 ≤ c) :
    LogCompletelyMonotoneOn (fun x ↦ f x ^ c) I := by
  refine LogCompletelyMonotoneOn.of_contDiffOn_log hI
    (fun x hx ↦ Real.rpow_pos_of_pos (hf.pos hx) c) ?_ fun n hn x hx ↦ ?_
  · exact ((hf.contDiffOn_log hI).const_smul c).congr fun x hx ↦ by
      simpa [smul_eq_mul] using Real.log_rpow (hf.pos hx) c
  · have hev : (fun t ↦ Real.log (f t ^ c)) =ᶠ[𝓝 x] fun t ↦ c * Real.log (f t) := by
      filter_upwards [hI.mem_nhds hx] with t ht
      exact Real.log_rpow (hf.pos ht) c
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
    have hrew : (-1 : ℝ) ^ n * (c * iteratedDeriv n (fun t ↦ Real.log (f t)) x) =
        c * ((-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (f t)) x) := by ring
    rw [hrew]
    exact mul_nonneg hc (hf.neg_one_pow_mul_iteratedDeriv_log_nonneg hn hx)

end LogCompletelyMonotoneOn

/-- Every strictly positive constant function `x ↦ c` (`c > 0`) is logarithmically completely
monotonic on any set `I`. -/
theorem logCompletelyMonotoneOn_const {c : ℝ} (hc : 0 < c) (I : Set ℝ) :
    LogCompletelyMonotoneOn (fun _ ↦ c) I := by
  refine ⟨fun _ _ ↦ hc, contDiffOn_const, fun n hn _ _ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [iteratedDeriv_const]

/-! ### Real Digamma Smoothness, Hurwitz Series, and Laplace Integral on `(0, ∞)` -/

private theorem real_digamma_eq_gaussSeries {x : ℝ} (hx : 0 < x) :
    Real.digamma x =
      -Real.eulerMascheroniConstant + ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / (x + k)) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := congrArg Complex.re (Complex.digamma_eq_gaussSeries hne)
  have hsum := Complex.reCLM.hasSum (Complex.summable_gaussSeries (x : ℂ)).hasSum
  dsimp only [Complex.reCLM_apply] at hsum
  simp only [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re] at hc
  rw [← hsum.tsum_eq] at hc
  refine hc.trans ?_
  congr 1
  refine tsum_congr fun k ↦ ?_
  have h1 : (1 : ℂ) / ((k : ℂ) + 1) = (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (1 : ℂ) / ((x : ℂ) + k) = (((1 : ℝ) / (x + k) : ℝ) : ℂ) := by push_cast; rfl
  change Complex.re (1 / ((k : ℂ) + 1) - 1 / ((x : ℂ) + k)) = _
  rw [h1, h2, ← Complex.ofReal_sub, Complex.ofReal_re]

private theorem summable_real_gaussSeries {x : ℝ} :
    Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / (x + k) := by
  have hsum := (Complex.reCLM.hasSum (Complex.summable_gaussSeries (x : ℂ)).hasSum).summable
  refine hsum.congr fun k ↦ ?_
  have h1 : (1 : ℂ) / ((k : ℂ) + 1) = (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (1 : ℂ) / ((x : ℂ) + k) = (((1 : ℝ) / (x + k) : ℝ) : ℂ) := by push_cast; rfl
  change Complex.re (1 / ((k : ℂ) + 1) - 1 / ((x : ℂ) + k)) = _
  rw [h1, h2, ← Complex.ofReal_sub, Complex.ofReal_re]

private theorem hasDerivAt_inv_add_nat_pow (m k : ℕ) {x : ℝ} (hxk : x + k ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (u + k) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 2) * ((m + 1).factorial : ℝ) / (x + k) ^ (m + 2)) x := by
  have hpow : HasDerivAt (fun u : ℝ ↦ (u + k) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (x + k) ^ m) x := by
    simpa [Pi.pow_def] using ((hasDerivAt_id' x).add_const (k : ℝ)).pow (m + 1)
  have hinv := (hpow.inv (pow_ne_zero (m + 1) hxk)).const_mul
    ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp [div_eq_mul_inv]
  · rw [Nat.factorial_succ]; push_cast
    rw [show ((x + (k : ℝ)) ^ (m + 1)) ^ 2 = (x + k) ^ m * (x + k) ^ (m + 2) by ring]
    have hxm : (x + (k : ℝ)) ^ m ≠ 0 := pow_ne_zero m hxk
    have hx2 : (x + (k : ℝ)) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hxk
    field_simp [hxm, hx2]; ring

private theorem summable_digamma_deriv_bound (m : ℕ) {c : ℝ} (_hc : 0 < c) :
    Summable fun k : ℕ ↦ ((m + 1).factorial : ℝ) / c ^ (m + 2) / ((k : ℝ) + 1) ^ (m + 2) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < m + 2))
  exact (hs.mul_left (((m + 1).factorial : ℝ) / c ^ (m + 2))).congr fun k ↦ by push_cast; ring

private theorem summable_digamma_series_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (m + 2) * ((m + 1).factorial : ℝ) / (x + k) ^ (m + 2) := by
  let c : ℝ := min x 1
  have hc : 0 < c := lt_min hx zero_lt_one
  refine (summable_digamma_deriv_bound m hc).of_norm_bounded fun k ↦ ?_
  have hck : c * ((k : ℝ) + 1) ≤ x + k := by
    have h1 : c ≤ x := min_le_left _ _
    have h2 : c ≤ 1 := min_le_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hxk _)]
  have hpow : (c * ((k : ℝ) + 1)) ^ (m + 2) ≤ (x + k) ^ (m + 2) := by gcongr
  calc
    ((m + 1).factorial : ℝ) / (x + k) ^ (m + 2)
      ≤ ((m + 1).factorial : ℝ) / (c * ((k : ℝ) + 1)) ^ (m + 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow
    _ = ((m + 1).factorial : ℝ) / c ^ (m + 2) / ((k : ℝ) + 1) ^ (m + 2) := by rw [mul_pow, div_div]

private theorem iteratedDeriv_digamma_and_hasDerivAt (m : ℕ) :
    (∀ x > 0, HasDerivAt (iteratedDeriv m Real.digamma)
        (∑' k : ℕ, (-1 : ℝ) ^ (m + 2) * ((m + 1).factorial : ℝ) / (x + k) ^ (m + 2)) x) ∧
      (1 ≤ m → ∀ x > 0,
        HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (x + k) ^ (m + 1))
          (iteratedDeriv m Real.digamma x)) := by
  induction m with
  | zero =>
    refine ⟨fun x hx ↦ ?_, fun h _ _ ↦ by omega⟩
    let δ : ℝ := x / 2
    have hδ : 0 < δ := half_pos hx
    let c : ℝ := min δ 1
    have hc : 0 < c := lt_min hδ zero_lt_one
    let g : ℕ → ℝ → ℝ := fun k y ↦ 1 / ((k : ℝ) + 1) - 1 / (y + k)
    let g' : ℕ → ℝ → ℝ := fun k y ↦ 1 / (y + k) ^ 2
    have hg_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ, HasDerivAt (g k) (g' k y) y := fun k y hy ↦ by
      have hy_pos : 0 < y := hδ.trans hy
      have hyk : y + k ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 := (hasDerivAt_const y (1 / ((k : ℝ) + 1))).sub
        (((hasDerivAt_id' y).add_const (k : ℝ)).inv hyk)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [g, one_div]
      · dsimp [g']; ring
    have hg_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ,
        ‖g' k y‖ ≤ ((0 + 1).factorial : ℝ) / c ^ (0 + 2) / ((k : ℝ) + 1) ^ (0 + 2) :=
      fun k y hy ↦ by
        have hck : c * ((k : ℝ) + 1) ≤ y + k := by
          have h1 : c ≤ δ := min_le_left _ _
          have h2 : c ≤ 1 := min_le_right _ _
          nlinarith [Set.mem_Ioi.mp hy, Nat.cast_nonneg (α := ℝ) k]
        have hyk : 0 < y + k := by linarith [hδ.trans hy, Nat.cast_nonneg (α := ℝ) k]
        dsimp only [g']
        rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (sq_pos_of_pos hyk))]
        have hpow : (c * ((k : ℝ) + 1)) ^ 2 ≤ (y + k) ^ 2 := by gcongr
        exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hpow).trans_eq (by
          rw [mul_pow, div_div]; norm_num [Nat.factorial])
    have hx_mem : x ∈ Set.Ioi δ := Set.mem_Ioi.mpr (half_lt_self hx)
    have htsum := hasDerivAt_tsum_of_isPreconnected (summable_digamma_deriv_bound 0 hc)
      isOpen_Ioi (convex_Ioi δ).isPreconnected hg_deriv hg_bound hx_mem
      (summable_real_gaussSeries (x := x)) hx_mem
    have hsum := htsum.const_add (-Real.eulerMascheroniConstant)
    refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [iteratedDeriv_zero, real_digamma_eq_gaussSeries hy]
    · exact tsum_congr fun k ↦ by dsimp [g']; simp
  | succ m ih =>
    have heq : ∀ y > 0, iteratedDeriv (m + 1) Real.digamma y =
        ∑' k : ℕ, (-1 : ℝ) ^ (m + 2) * ((m + 1).factorial : ℝ) / (y + k) ^ (m + 2) :=
      fun y hy ↦ by rw [iteratedDeriv_succ, (ih.1 y hy).deriv]
    refine ⟨fun x hx ↦ ?_, fun _ x hx ↦ ?_⟩
    · let δ : ℝ := x / 2
      have hδ : 0 < δ := half_pos hx
      let c : ℝ := min δ 1
      have hc : 0 < c := lt_min hδ zero_lt_one
      let g : ℕ → ℝ → ℝ :=
        fun k y ↦ (-1 : ℝ) ^ (m + 2) * ((m + 1).factorial : ℝ) / (y + k) ^ (m + 2)
      let g' : ℕ → ℝ → ℝ :=
        fun k y ↦ (-1 : ℝ) ^ (m + 3) * ((m + 2).factorial : ℝ) / (y + k) ^ (m + 3)
      have hg_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ, HasDerivAt (g k) (g' k y) y := fun k y hy ↦ by
        have hyk : y + k ≠ 0 := by linarith [hδ.trans hy, Nat.cast_nonneg (α := ℝ) k]
        exact hasDerivAt_inv_add_nat_pow (m + 1) k hyk
      have hg_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ,
          ‖g' k y‖ ≤ ((m + 2).factorial : ℝ) / c ^ (m + 3) / ((k : ℝ) + 1) ^ (m + 3) :=
        fun k y hy ↦ by
          have hck : c * ((k : ℝ) + 1) ≤ y + k := by
            have h1 : c ≤ δ := min_le_left _ _
            have h2 : c ≤ 1 := min_le_right _ _
            nlinarith [Set.mem_Ioi.mp hy, Nat.cast_nonneg (α := ℝ) k]
          have hyk : 0 < y + k := by linarith [hδ.trans hy, Nat.cast_nonneg (α := ℝ) k]
          dsimp only [g']
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hyk _)]
          have hpow : (c * ((k : ℝ) + 1)) ^ (m + 3) ≤ (y + k) ^ (m + 3) := by gcongr
          calc
            ((m + 2).factorial : ℝ) / (y + k) ^ (m + 3)
              ≤ ((m + 2).factorial : ℝ) / (c * ((k : ℝ) + 1)) ^ (m + 3) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow
            _ = ((m + 2).factorial : ℝ) / c ^ (m + 3) / ((k : ℝ) + 1) ^ (m + 3) := by
                rw [mul_pow, div_div]
      have hx_mem : x ∈ Set.Ioi δ := Set.mem_Ioi.mpr (half_lt_self hx)
      have htsum := hasDerivAt_tsum_of_isPreconnected (summable_digamma_deriv_bound (m + 1) hc)
        isOpen_Ioi (convex_Ioi δ).isPreconnected hg_deriv hg_bound hx_mem
        (summable_digamma_series_of_pos m hx) hx_mem
      refine htsum.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact heq y hy
    · rw [heq x hx]
      exact (summable_digamma_series_of_pos m hx).hasSum

/-- Smoothness (`C^∞`) of `Real.digamma` on `(0, ∞)`. -/
theorem contDiffOn_digamma_Ioi : ContDiffOn ℝ ∞ Real.digamma (Set.Ioi 0) := by
  refine contDiffOn_of_differentiableOn_deriv (n := (⊤ : ℕ∞)) fun m _ x hx ↦ ?_
  have hd : DifferentiableAt ℝ (iteratedDeriv m Real.digamma) x :=
    ((iteratedDeriv_digamma_and_hasDerivAt m).1 x hx).differentiableAt
  refine hd.differentiableWithinAt.congr (fun y hy ↦ ?_) ?_
  · exact iteratedDerivWithin_of_isOpen isOpen_Ioi hy
  · exact iteratedDerivWithin_of_isOpen isOpen_Ioi hx

/-- Hurwitz partial-fraction series for `iteratedDeriv m Real.digamma x` (`m ≥ 1`, `x > 0`). -/
theorem hasSum_iteratedDeriv_digamma_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (x + k) ^ (m + 1))
      (iteratedDeriv m Real.digamma x) :=
  (iteratedDeriv_digamma_and_hasDerivAt m).2 hm x hx

/-- Strict alternating-sign positivity `0 < (-1)^(m + 1) * iteratedDeriv m Real.digamma x` for
`m ≥ 1` and `x > 0`. -/
theorem neg_one_pow_mul_iteratedDeriv_digamma_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma x := by
  have hp' : HasSum (fun k : ℕ ↦ (m.factorial : ℝ) / (x + k) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma x) :=
    ((hasSum_iteratedDeriv_digamma_of_pos hm hx).mul_left ((-1 : ℝ) ^ (m + 1))).congr_fun fun k ↦ by
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hterm (k : ℕ) : 0 < (m.factorial : ℝ) / (x + k) ^ (m + 1) := by
    have : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  exact hasSum_lt (f := 0) (i := 0) (fun k ↦ (hterm k).le) (hterm 0) hasSum_zero hp'

/-- `Real.digamma` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_digamma_Ioi : StrictMonoOn Real.digamma (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) contDiffOn_digamma_Ioi.continuousOn fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  simpa [iteratedDeriv_one] using neg_one_pow_mul_iteratedDeriv_digamma_pos (le_refl 1) hx

private theorem hasSum_geometric_exp_neg {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ Real.exp (-(k : ℝ) * t)) ((1 - Real.exp (-t))⁻¹) := by
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  refine (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le hlt).congr_fun fun k ↦ ?_
  rw [← Real.exp_nat_mul]; ring_nf

private theorem lintegral_pow_mul_exp_div_one_sub_exp {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t))) =
      ENNReal.ofReal ((-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma x) := by
  let g : ℕ → ℝ → ℝ := fun k t ↦ t ^ m * Real.exp (-((x + k) * t))
  have hg_nn (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ g k t := by dsimp [g]; positivity
  have hpoint (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal (t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t))) =
        ∑' k : ℕ, ENNReal.ofReal (g k t) := by
    have hsum : HasSum (fun k : ℕ ↦ g k t) (t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t))) := by
      have hg := (hasSum_geometric_exp_neg ht).mul_left (t ^ m * Real.exp (-x * t))
      rw [← div_eq_mul_inv] at hg
      exact hg.congr_fun fun k ↦ by
        dsimp only [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k ht) hsum.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
    lintegral_tsum fun k ↦ (by fun_prop : Measurable fun t ↦ ENNReal.ofReal (g k t)).aemeasurable]
  have hterm (k : ℕ) : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g k t) =
      ENNReal.ofReal ((m.factorial : ℝ) / (x + k) ^ (m + 1)) := by
    have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint : IntegrableOn (g k) (Set.Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hxk)
        |>.congr_fun (fun t _ ↦ by dsimp [g]; rw [add_sub_cancel_right, Real.rpow_natCast])
          measurableSet_Ioi
    have hval : ∫ t in Set.Ioi (0 : ℝ), g k t = (m.factorial : ℝ) / (x + k) ^ (m + 1) := by
      have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hxk
      rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow hxk.le,
        show (x + (k : ℝ)) ^ ((m : ℝ) + 1) = (x + k) ^ (m + 1) by
          exact_mod_cast Real.rpow_natCast (x + k) (m + 1)] at he
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), g k t =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (m : ℝ) * Real.exp (-((x + k) * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [g]; rw [Real.rpow_natCast]
      rw [hcongr, he, div_eq_inv_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hg_nn k ht), hval]
  simp_rw [hterm]
  have hp' : HasSum (fun k : ℕ ↦ (m.factorial : ℝ) / (x + k) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma x) :=
    ((hasSum_iteratedDeriv_digamma_of_pos hm hx).mul_left ((-1 : ℝ) ^ (m + 1))).congr_fun fun k ↦ by
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
    have : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity) hp'.summable, hp'.tsum_eq]

/-- Integrability of `t ↦ t^m * exp (-x * t) / (1 - exp (-t))` on `(0, ∞)` for `m ≥ 1` and `x > 0`.
-/
theorem integrableOn_pow_mul_exp_div_one_sub_exp_Ioi {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t))) (Set.Ioi 0) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
    have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    positivity), lintegral_pow_mul_exp_div_one_sub_exp hm hx]
  exact ENNReal.ofReal_lt_top

/-- Laplace integral representation of `iteratedDeriv m Real.digamma` (`m ≥ 1`, `x > 0`):
`(-1)^(m + 1) * iteratedDeriv m Real.digamma x = ∫ t in Set.Ioi 0, t^m e^{-x t} / (1 - e^{-t})`. -/
theorem neg_one_pow_mul_iteratedDeriv_digamma_eq_integral {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : 0 < x) :
    (-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma x =
      ∫ t in Set.Ioi 0, t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
    lintegral_pow_mul_exp_div_one_sub_exp hm hx,
    ENNReal.toReal_ofReal (neg_one_pow_mul_iteratedDeriv_digamma_pos hm hx).le]

/-! ### Section 2, Lemma 1: Monotonicity of `x ↦ x^c * |iteratedDeriv n Real.digamma x|` -/

private theorem div_one_sub_exp_neg_bounds {s : ℝ} (hs : 0 < s) :
    1 ≤ s / (1 - Real.exp (-s)) ∧ s / (1 - Real.exp (-s)) ≤ 1 + s := by
  have hden : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hlow : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  have hup : s ≤ (1 + s) * (1 - Real.exp (-s)) := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp s) (Real.exp_nonneg (-s))
    rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    nlinarith [Real.exp_pos (-s)]
  exact ⟨(one_le_div hden).mpr hlow, (div_le_iff₀ hden).mpr hup⟩

private theorem strictMonoOn_div_one_sub_exp_neg :
    StrictMonoOn (fun s : ℝ ↦ s / (1 - Real.exp (-s))) (Set.Ioi 0) := by
  let q : ℝ → ℝ := fun s ↦ s / (1 - Real.exp (-s))
  have hden_pos : ∀ s > 0, 0 < 1 - Real.exp (-s) := fun s hs ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hcont : ContinuousOn q (Set.Ioi 0) :=
    continuousOn_id.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
      fun s hs ↦ (hden_pos s hs).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun s hs ↦ ?_
  rw [interior_Ioi] at hs
  have hds : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-s)) s :=
    (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_neg s).exp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdq : HasDerivAt q
      ((1 * (1 - Real.exp (-s)) - s * Real.exp (-s)) / (1 - Real.exp (-s)) ^ 2) s :=
    (hasDerivAt_id s).div hds (hden_pos s hs).ne'
  rw [hdq.deriv]
  refine div_pos ?_ (sq_pos_of_pos (hden_pos s hs))
  have hstrict : s + 1 < Real.exp s := by
    have hsum := Real.sum_le_exp_of_nonneg hs.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat] at hsum
    have hs2 : 0 < s ^ 2 / 2 := div_pos (sq_pos_of_pos hs) two_pos
    linarith
  have hmul := mul_lt_mul_of_pos_right hstrict (Real.exp_pos (-s))
  rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private theorem pow_mul_abs_polygamma_eq_scaled_integral {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    x ^ n * |iteratedDeriv n Real.digamma x| =
      ∫ u in Set.Ioi (0 : ℝ),
        u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x)))) := by
  have hsign := neg_one_pow_mul_iteratedDeriv_digamma_pos hn hx
  have habs : |iteratedDeriv n Real.digamma x| =
      (-1 : ℝ) ^ (n + 1) * iteratedDeriv n Real.digamma x := by
    rcases neg_one_pow_eq_or ℝ (n + 1) with hp | hm
    · rw [hp, one_mul] at hsign ⊢
      exact abs_of_pos hsign
    · rw [hm, neg_one_mul] at hsign ⊢
      exact abs_of_neg (neg_pos.mp hsign)
  rw [habs, neg_one_pow_mul_iteratedDeriv_digamma_eq_integral hn hx, ← integral_const_mul]
  let G : ℝ → ℝ := fun u ↦ u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x))))
  have hscale := integral_comp_mul_left_Ioi' G 0 hx
  simp only [mul_zero, smul_eq_mul] at hscale
  rw [← hscale, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (_ht : 0 < t) ↦ ?_
  dsimp only [G]
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hdiv : x * t / x = t := mul_div_cancel_left₀ t hx.ne'
  have hexp : Real.exp (-(x * t)) = Real.exp (-x * t) := by ring_nf
  have hxn : x ^ n = x * x ^ (n - 1) := by rw [← pow_succ', hn_eq]
  have htn : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, hn_eq]
  rw [hdiv, hexp, mul_pow, hxn, htn]
  ring

private theorem integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-u)) (Set.Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) one_pos)
    |>.congr_fun (fun u _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi

private theorem integrableOn_scaled_polygamma_integrand {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x)))))
      (Set.Ioi 0) := by
  have hdom : IntegrableOn
      (fun u : ℝ ↦ u ^ (n - 1) * Real.exp (-u) + (1 / x) * (u ^ n * Real.exp (-u)))
      (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi (n - 1)).add
      ((integrableOn_pow_mul_exp_neg_Ioi n).const_mul (1 / x))
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  obtain ⟨h1, h2⟩ := div_one_sub_exp_neg_bounds (div_pos hu hx)
  have hnn : 0 ≤ u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x)))) :=
    mul_nonneg (by positivity) (zero_le_one.trans h1)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  calc
    u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x))))
        ≤ u ^ (n - 1) * Real.exp (-u) * (1 + u / x) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = u ^ (n - 1) * Real.exp (-u) + (1 / x) * ((u ^ (n - 1) * u) * Real.exp (-u)) := by ring
    _ = u ^ (n - 1) * Real.exp (-u) + (1 / x) * (u ^ n * Real.exp (-u)) := by
          rw [← pow_succ, hn_eq]

/-- For every integer `n ≥ 1`, the function `x ↦ x ^ n * |iteratedDeriv n Real.digamma x|` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_pow_mul_abs_polygamma {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x : ℝ ↦ x ^ n * |iteratedDeriv n Real.digamma x|) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [pow_mul_abs_polygamma_eq_scaled_integral hn hx,
    pow_mul_abs_polygamma_eq_scaled_integral hn hy]
  have hint_x := integrableOn_scaled_polygamma_integrand hn hx
  have hint_y := integrableOn_scaled_polygamma_integrand hn hy
  rw [← sub_pos, ← integral_sub hint_x hint_y]
  have hpos_ae : ∀ u ∈ Set.Ioi (0 : ℝ),
      0 < u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x)))) -
        u ^ (n - 1) * Real.exp (-u) * ((u / y) / (1 - Real.exp (-(u / y)))) := by
    intro u (hu : 0 < u)
    have hlt_div : u / y < u / x := div_lt_div_of_pos_left hu hx hxy
    have hq_lt := strictMonoOn_div_one_sub_exp_neg (div_pos hu hy) (div_pos hu hx) hlt_div
    have hfac : 0 < u ^ (n - 1) * Real.exp (-u) := by positivity
    nlinarith
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hpos_ae u hu).le)
    (hint_x.sub hint_y)).mpr (by
      have hsub : Set.Ioi (0 : ℝ) ⊆
          Function.support (fun u ↦
            u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x)))) -
              u ^ (n - 1) * Real.exp (-u) * ((u / y) / (1 - Real.exp (-(u / y))))) ∩
            Set.Ioi 0 := fun u hu ↦ ⟨(hpos_ae u hu).ne', hu⟩
      exact (by simp : (0 : ℝ≥0∞) < volume (Set.Ioi (0 : ℝ))).trans_le (measure_mono hsub))

private theorem one_le_pow_mul_abs_polygamma {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    1 ≤ x ^ n * |iteratedDeriv n Real.digamma x| := by
  rw [pow_mul_abs_polygamma_eq_scaled_integral hn hx]
  have hgamma : ∫ u in Set.Ioi (0 : ℝ), u ^ (n - 1) * Real.exp (-u) = ((n - 1).factorial : ℝ) := by
    have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := ((n - 1 : ℕ) : ℝ) + 1) (by positivity) one_pos
    simp only [add_sub_cancel_right, one_mul, one_div, inv_one, Real.one_rpow,
      Real.Gamma_nat_eq_factorial] at he
    exact (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [Real.rpow_natCast]).trans he
  have hle : ∫ u in Set.Ioi (0 : ℝ), u ^ (n - 1) * Real.exp (-u) ≤
      ∫ u in Set.Ioi (0 : ℝ),
        u ^ (n - 1) * Real.exp (-u) * ((u / x) / (1 - Real.exp (-(u / x)))) := by
    refine setIntegral_mono_on (integrableOn_pow_mul_exp_neg_Ioi (n - 1))
      (integrableOn_scaled_polygamma_integrand hn hx) measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    obtain ⟨h1, _⟩ := div_one_sub_exp_neg_bounds (div_pos hu hx)
    exact le_mul_of_one_le_right (by positivity) h1
  have hfac : (1 : ℝ) ≤ ((n - 1).factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos (n - 1))
  linarith

/-- **Alzer's polygamma monotonicity characterization**: for every integer `n ≥ 1` and `c : ℝ`,
the function `x ↦ x ^ c * |iteratedDeriv n Real.digamma x|` is nonincreasing on `(0, ∞)` if and
only if `c ≤ n`. -/
theorem antitoneOn_rpow_mul_abs_polygamma_iff {n : ℕ} (hn : 1 ≤ n) {c : ℝ} :
    AntitoneOn (fun x : ℝ ↦ x ^ c * |iteratedDeriv n Real.digamma x|) (Set.Ioi 0) ↔
      c ≤ (n : ℝ) := by
  constructor
  · intro hanti
    by_contra hlt
    push Not at hlt
    have hpos_sub : 0 < c - (n : ℝ) := sub_pos.mpr hlt
    have htend : Tendsto (fun x : ℝ ↦ x ^ (c - (n : ℝ))) atTop atTop :=
      tendsto_rpow_atTop hpos_sub
    have hev := (htend.eventually_gt_atTop |iteratedDeriv n Real.digamma 1|).and
      (eventually_ge_atTop (1 : ℝ))
    obtain ⟨x, hx_gt, hx1⟩ := hev.exists
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    have h1_ge : |iteratedDeriv n Real.digamma 1| ≥ x ^ c * |iteratedDeriv n Real.digamma x| := by
      simpa using hanti one_pos hx_pos hx1
    have hsplit : x ^ c * |iteratedDeriv n Real.digamma x| =
        x ^ (c - (n : ℝ)) * (x ^ n * |iteratedDeriv n Real.digamma x|) := by
      rw [← mul_assoc, ← Real.rpow_natCast x n, ← Real.rpow_add hx_pos, sub_add_cancel]
    have hlow : x ^ (c - (n : ℝ)) ≤
        x ^ (c - (n : ℝ)) * (x ^ n * |iteratedDeriv n Real.digamma x|) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hx_pos.le (c - (n : ℝ)))
        (one_le_pow_mul_abs_polygamma hn hx_pos)
    linarith
  · intro hcn x (hx : 0 < x) y (hy : 0 < y) hxy
    dsimp only
    have hsplit (z : ℝ) (hz : 0 < z) :
        z ^ c * |iteratedDeriv n Real.digamma z| =
          z ^ (c - (n : ℝ)) * (z ^ n * |iteratedDeriv n Real.digamma z|) := by
      rw [← mul_assoc, ← Real.rpow_natCast z n, ← Real.rpow_add hz, sub_add_cancel]
    rw [hsplit x hx, hsplit y hy]
    have hrpow : y ^ (c - (n : ℝ)) ≤ x ^ (c - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx hxy (sub_nonpos.mpr hcn)
    have hpoly : y ^ n * |iteratedDeriv n Real.digamma y| ≤
        x ^ n * |iteratedDeriv n Real.digamma x| :=
      (strictAntiOn_pow_mul_abs_polygamma hn).antitoneOn hx hy hxy
    exact mul_le_mul hrpow hpoly (by positivity) (Real.rpow_nonneg hx.le _)

/-! ### Section 2, Lemma 2: Two-Endpoint Monotone l'Hôpital Rule -/

private theorem deriv_pos_or_deriv_neg_of_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg : DifferentiableOn ℝ g (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < deriv g x) ∨ (∀ x ∈ Set.Ioo a b, deriv g x < 0) := by
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt g (deriv g x) (Set.Ioo a b) x := fun x hx ↦
    ((hg x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.hasDerivWithinAt
  exact (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b) hderiv hne).symm

private theorem strictMonoOn_or_strictAntiOn_Icc_of_deriv_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hgc : ContinuousOn g (Set.Icc a b))
    (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) :
    StrictMonoOn g (Set.Icc a b) ∨ StrictAntiOn g (Set.Icc a b) := by
  have hm_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hm_mem) with hmid_neg | hmid_pos
  · right
    have hneg : ∀ x ∈ Set.Ioo a b, deriv g x < 0 :=
      (deriv_pos_or_deriv_neg_of_ne_zero hgd hne).resolve_left fun hpos ↦
        (hmid_neg.trans (hpos _ hm_mem)).false
    exact strictAntiOn_of_deriv_neg (convex_Icc a b) hgc fun x hx ↦
      hneg x (interior_Icc (a := a) (b := b) ▸ hx)
  · left
    have hpos : ∀ x ∈ Set.Ioo a b, 0 < deriv g x :=
      (deriv_pos_or_deriv_neg_of_ne_zero hgd hne).resolve_right fun hneg ↦
        ((hneg _ hm_mem).trans hmid_pos).false
    exact strictMonoOn_of_deriv_pos (convex_Icc a b) hgc fun x hx ↦
      hpos x (interior_Icc (a := a) (b := b) ▸ hx)

private theorem mediant_sub_div_of_same_sign {A B u v : ℝ}
    (huv : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0)) :
    u ≠ 0 ∧ v ≠ 0 ∧ 0 < v / (u + v) ∧
      (A + B) / (u + v) - A / u = (v / (u + v)) * (B / v - A / u) := by
  have hsigns : u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ 0 < v / (u + v) := by
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨hu.ne', hv.ne', by linarith, div_pos hv (by linarith)⟩
    · exact ⟨hu.ne, hv.ne, by linarith, div_pos_of_neg_of_neg hv (by linarith)⟩
  rcases hsigns with ⟨hu, hv, huv_ne, hpos⟩
  refine ⟨hu, hv, hpos, ?_⟩
  field_simp [hu, hv, huv_ne]
  ring

private theorem exists_deriv_div_decomp_left {f g : ℝ → ℝ} {a b x y : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t ≠ 0)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x < y) :
    ∃ ξ₁ ∈ Set.Ioo a b, ∃ ξ₂ ∈ Set.Ioo a b, ∃ lam : ℝ,
      ξ₁ < ξ₂ ∧ 0 < lam ∧
      (f y - f a) / (g y - g a) - (f x - f a) / (g x - g a) =
        lam * (deriv f ξ₂ / deriv g ξ₂ - deriv f ξ₁ / deriv g ξ₁) := by
  have hab : a < b := hx.1.trans hx.2
  have hax_sub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2.le
  have hxy_sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1.le hy.2.le
  have hax_oo : Set.Ioo a x ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hx.2.le
  have hxy_oo : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1.le hy.2.le
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hx_mem : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
  have hy_mem : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
  have huv : (0 < g x - g a ∧ 0 < g y - g x) ∨ (g x - g a < 0 ∧ g y - g x < 0) := by
    rcases strictMonoOn_or_strictAntiOn_Icc_of_deriv_ne_zero hab hgc hgd hg' with hmono | hanti
    · exact Or.inl ⟨sub_pos.mpr (hmono ha_mem hx_mem hx.1), sub_pos.mpr (hmono hx_mem hy_mem hxy)⟩
    · exact Or.inr ⟨sub_neg.mpr (hanti ha_mem hx_mem hx.1), sub_neg.mpr (hanti hx_mem hy_mem hxy)⟩
  obtain ⟨hu, hv, hlam, hmed⟩ :=
    mediant_sub_div_of_same_sign (A := f x - f a) (B := f y - f x) huv
  obtain ⟨ξ₁, hξ₁_ax, hcmvt₁⟩ := exists_ratio_deriv_eq_ratio_slope f hx.1
    (hfc.mono hax_sub) (hfd.mono hax_oo) g (hgc.mono hax_sub) (hgd.mono hax_oo)
  obtain ⟨ξ₂, hξ₂_xy, hcmvt₂⟩ := exists_ratio_deriv_eq_ratio_slope f hxy
    (hfc.mono hxy_sub) (hfd.mono hxy_oo) g (hgc.mono hxy_sub) (hgd.mono hxy_oo)
  have hξ₁ : ξ₁ ∈ Set.Ioo a b := hax_oo hξ₁_ax
  have hξ₂ : ξ₂ ∈ Set.Ioo a b := hxy_oo hξ₂_xy
  have hslope₁ : (f x - f a) / (g x - g a) = deriv f ξ₁ / deriv g ξ₁ := by
    rw [div_eq_div_iff hu (hg' ξ₁ hξ₁)]; linarith [hcmvt₁]
  have hslope₂ : (f y - f x) / (g y - g x) = deriv f ξ₂ / deriv g ξ₂ := by
    rw [div_eq_div_iff hv (hg' ξ₂ hξ₂)]; linarith [hcmvt₂]
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, (g y - g x) / ((g x - g a) + (g y - g x)),
    hξ₁_ax.2.trans hξ₂_xy.1, hlam, ?_⟩
  have hadd_f : (f x - f a) + (f y - f x) = f y - f a := by ring
  have hadd_g : (g x - g a) + (g y - g x) = g y - g a := by ring
  rw [← hadd_f, ← hadd_g, hmed, hadd_g, hslope₁, hslope₂]

private theorem exists_deriv_div_decomp_right {f g : ℝ → ℝ} {a b x y : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t ≠ 0)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x < y) :
    ∃ ξ₁ ∈ Set.Ioo a b, ∃ ξ₂ ∈ Set.Ioo a b, ∃ lam : ℝ,
      ξ₁ < ξ₂ ∧ 0 < lam ∧
      (f y - f b) / (g y - g b) - (f x - f b) / (g x - g b) =
        lam * (deriv f ξ₂ / deriv g ξ₂ - deriv f ξ₁ / deriv g ξ₁) := by
  have hmaps_cc : Set.MapsTo Neg.neg (Set.Icc (-b) (-a)) (Set.Icc a b) := fun _ ht ↦
    ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hmaps_oo : Set.MapsTo Neg.neg (Set.Ioo (-b) (-a)) (Set.Ioo a b) := fun _ ht ↦
    ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
  have hderiv_neg : ∀ {h : ℝ → ℝ}, DifferentiableOn ℝ h (Set.Ioo a b) →
      ∀ t ∈ Set.Ioo (-b) (-a), HasDerivAt (fun s ↦ h (-s)) (-deriv h (-t)) t := by
    intro h hhd t ht
    have hdiff : DifferentiableAt ℝ h (-t) :=
      (hhd (-t) (hmaps_oo ht)).differentiableAt (isOpen_Ioo.mem_nhds (hmaps_oo ht))
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hdiff.hasDerivAt.comp t (hasDerivAt_neg t)
  have hfd' : DifferentiableOn ℝ (fun t ↦ f (-t)) (Set.Ioo (-b) (-a)) := fun t ht ↦
    (hderiv_neg hfd t ht).differentiableAt.differentiableWithinAt
  have hgd' : DifferentiableOn ℝ (fun t ↦ g (-t)) (Set.Ioo (-b) (-a)) := fun t ht ↦
    (hderiv_neg hgd t ht).differentiableAt.differentiableWithinAt
  have hg'_neg : ∀ t ∈ Set.Ioo (-b) (-a), deriv (fun s ↦ g (-s)) t ≠ 0 := fun t ht ↦ by
    rw [(hderiv_neg hgd t ht).deriv]
    exact neg_ne_zero.mpr (hg' (-t) (hmaps_oo ht))
  have hfc' : ContinuousOn (fun t ↦ f (-t)) (Set.Icc (-b) (-a)) :=
    hfc.comp continuous_neg.continuousOn hmaps_cc
  have hgc' : ContinuousOn (fun t ↦ g (-t)) (Set.Icc (-b) (-a)) :=
    hgc.comp continuous_neg.continuousOn hmaps_cc
  obtain ⟨η₁, hη₁, η₂, hη₂, lam, hη_lt, hlam, heq⟩ := exists_deriv_div_decomp_left
    hfc' hgc' hfd' hgd' hg'_neg ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩
    ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩ (neg_lt_neg hxy)
  refine ⟨-η₂, hmaps_oo hη₂, -η₁, hmaps_oo hη₁, lam, neg_lt_neg hη_lt, hlam, ?_⟩
  have hr₁ : deriv (fun s ↦ f (-s)) η₁ / deriv (fun s ↦ g (-s)) η₁ =
      deriv f (-η₁) / deriv g (-η₁) := by
    rw [(hderiv_neg hfd η₁ hη₁).deriv, (hderiv_neg hgd η₁ hη₁).deriv, neg_div_neg_eq]
  have hr₂ : deriv (fun s ↦ f (-s)) η₂ / deriv (fun s ↦ g (-s)) η₂ =
      deriv f (-η₂) / deriv g (-η₂) := by
    rw [(hderiv_neg hfd η₂ hη₂).deriv, (hderiv_neg hgd η₂ hη₂).deriv, neg_div_neg_eq]
  simp only [neg_neg] at heq
  rw [hr₁, hr₂] at heq
  linarith

/-- **Two-endpoint monotone l'Hôpital rule (nondecreasing)**: if `f` and `g` are continuous on
`[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is nondecreasing on `(a, b)`, then both
`x ↦ (f x - f a) / (g x - g a)` and `x ↦ (f x - f b) / (g x - g b)` are nondecreasing on
`(a, b)`. -/
theorem monotoneOn_div_sub_endpoints_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) ∧
      MonotoneOn (fun x ↦ (f x - f b) / (g x - g b)) (Set.Ioo a b) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
      exists_deriv_div_decomp_left hfc hgc hfd hgd hg' hx hy hlt
    exact sub_nonneg.mp (heq ▸ mul_nonneg hlam.le (sub_nonneg.mpr (hmono hξ₁ hξ₂ hξ_lt.le)))
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
      exists_deriv_div_decomp_right hfc hgc hfd hgd hg' hx hy hlt
    exact sub_nonneg.mp (heq ▸ mul_nonneg hlam.le (sub_nonneg.mpr (hmono hξ₁ hξ₂ hξ_lt.le)))

/-- **Two-endpoint monotone l'Hôpital rule (nonincreasing)**: if `f` and `g` are continuous on
`[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is nonincreasing on `(a, b)`, then both
`x ↦ (f x - f a) / (g x - g a)` and `x ↦ (f x - f b) / (g x - g b)` are nonincreasing on
`(a, b)`. -/
theorem antitoneOn_div_sub_endpoints_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) ∧
      AntitoneOn (fun x ↦ (f x - f b) / (g x - g b)) (Set.Ioo a b) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
      exists_deriv_div_decomp_left hfc hgc hfd hgd hg' hx hy hlt
    exact sub_nonpos.mp
      (heq ▸ mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr (hanti hξ₁ hξ₂ hξ_lt.le)))
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
      exists_deriv_div_decomp_right hfc hgc hfd hgd hg' hx hy hlt
    exact sub_nonpos.mp
      (heq ▸ mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr (hanti hξ₁ hξ₂ hξ_lt.le)))

/-! ### Section 2, Lemma 4: Logarithmic Complete Monotonicity of `1 / f` -/

private theorem completelyMonotoneOn_one_div_of_deriv {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hpos : ∀ x ∈ I, 0 < f x) (hdiff : DifferentiableOn ℝ f I)
    (hf' : TauCeti.CompletelyMonotoneOn (deriv f) I) :
    TauCeti.CompletelyMonotoneOn (fun x ↦ 1 / f x) I := by
  rw [completelyMonotoneOn_open_iff hI] at hf' ⊢
  have hf_smooth : ContDiffOn ℝ ∞ f I :=
    (contDiffOn_infty_iff_deriv_of_isOpen hI).mpr ⟨hdiff, hf'.1⟩
  let g : ℝ → ℝ := fun x ↦ 1 / f x
  have hg_smooth : ContDiffOn ℝ ∞ g I :=
    contDiffOn_const.div hf_smooth fun x hx ↦ (hpos x hx).ne'
  refine ⟨hg_smooth, fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · intro x hx
      have hgx : 0 < g x := one_div_pos.mpr (hpos x hx)
      simpa [g, iteratedDeriv_zero] using hgx.le
    · intro x hx
      let m := k + 1
      have hfm : ContDiffAt ℝ (m : WithTop ℕ∞) f x :=
        (hf_smooth.contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      have hgm : ContDiffAt ℝ (m : WithTop ℕ∞) g x :=
        (hg_smooth.contDiffAt (hI.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      have hev_one : f * g =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hI.mem_nhds hx] with t ht
        dsimp [g]
        exact mul_one_div_cancel (hpos t ht).ne'
      have hzero : iteratedDeriv m (f * g) x = 0 := by
        rw [hev_one.iteratedDeriv_eq m]
        simp [m, iteratedDeriv_const]
      rw [iteratedDeriv_mul hfm hgm, show m + 1 = m + 1 from rfl] at hzero
      have hzero' : ∑ j ∈ Finset.range m,
            (m.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f x *
              iteratedDeriv (m - (j + 1)) g x + f x * iteratedDeriv m g x = 0 := by
        simpa only [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
          iteratedDeriv_zero, Nat.sub_zero] using hzero
      have hsum_id : f x * ((-1 : ℝ) ^ m * iteratedDeriv m g x) =
          ∑ j ∈ Finset.range m,
            ((m.choose (j + 1) : ℝ) *
              ((-1 : ℝ) ^ j * iteratedDeriv j (deriv f) x) *
              ((-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) g x)) := by
        have hmul_eq : (-1 : ℝ) ^ m * (f x * iteratedDeriv m g x) =
            -((-1 : ℝ) ^ m *
              ∑ j ∈ Finset.range m,
                (m.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f x *
                  iteratedDeriv (m - (j + 1)) g x) := by
          have h1 := congrArg (fun u ↦ (-1 : ℝ) ^ m * u) hzero'
          linarith
        calc
          f x * ((-1 : ℝ) ^ m * iteratedDeriv m g x)
              = (-1 : ℝ) ^ m * (f x * iteratedDeriv m g x) := by ring
          _ = ∑ j ∈ Finset.range m,
                (-((-1 : ℝ) ^ m)) *
                  ((m.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f x *
                    iteratedDeriv (m - (j + 1)) g x) := by
                rw [hmul_eq, ← neg_mul, Finset.mul_sum]
          _ = ∑ j ∈ Finset.range m,
                ((m.choose (j + 1) : ℝ) *
                  ((-1 : ℝ) ^ j * iteratedDeriv j (deriv f) x) *
                  ((-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) g x)) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjm : j < m := Finset.mem_range.mp hj
                have hsub : m - (j + 1) = k - j := by omega
                have hpow : -((-1 : ℝ) ^ m) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) := by
                  have hadd : j + (k - j) = k := by omega
                  rw [← pow_add, hadd]
                  dsimp [m]
                  rw [pow_succ]
                  ring
                rw [hsub, iteratedDeriv_succ', hpow]
                ring
      have hsum_nn : 0 ≤ f x * ((-1 : ℝ) ^ m * iteratedDeriv m g x) := by
        rw [hsum_id]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hj_lt : k - j < m := by omega
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf'.2 j x hx)) (ih (k - j) hj_lt x hx)
      exact nonneg_of_mul_nonneg_right hsum_nn (hpos x hx)

/-- If `f` is strictly positive and differentiable on an open set `I ⊆ ℝ` and `deriv f` is
completely monotonic on `I`, then `x ↦ 1 / f x` is logarithmically completely monotonic on `I`. -/
theorem logCompletelyMonotoneOn_one_div_of_completelyMonotoneOn_deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hpos : ∀ x ∈ I, 0 < f x) (hdiff : DifferentiableOn ℝ f I)
    (hf' : TauCeti.CompletelyMonotoneOn (deriv f) I) :
    LogCompletelyMonotoneOn (fun x ↦ 1 / f x) I := by
  have hcm_inv := completelyMonotoneOn_one_div_of_deriv hI hpos hdiff hf'
  have hinv_pos : ∀ x ∈ I, 0 < 1 / f x := fun x hx ↦ one_div_pos.mpr (hpos x hx)
  rw [logCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_deriv_log hI]
  refine ⟨hinv_pos, hcm_inv.contDiffOn, ?_⟩
  have hprod := completelyMonotoneOn_mul_open hI hf' hcm_inv
  rw [completelyMonotoneOn_open_iff hI] at hprod ⊢
  have heq : Set.EqOn (fun x ↦ -deriv (fun t ↦ Real.log (1 / f t)) x)
      (fun x ↦ deriv f x * (1 / f x)) I := by
    intro x hx
    dsimp only
    have hfx_diff : DifferentiableAt ℝ f x := hdiff.differentiableAt (hI.mem_nhds hx)
    have hlog_eq : (fun t ↦ Real.log (1 / f t)) =ᶠ[𝓝 x] fun t ↦ -Real.log (f t) := by
      filter_upwards [hI.mem_nhds hx] with t _
      rw [one_div, Real.log_inv]
    have hd : HasDerivAt (fun t ↦ -Real.log (f t)) (-(deriv f x / f x)) x :=
      (hfx_diff.hasDerivAt.log (hpos x hx).ne').neg
    rw [hlog_eq.deriv_eq, hd.deriv, neg_neg, div_eq_mul_one_div]
  refine ⟨hprod.1.congr heq, fun n x hx ↦ ?_⟩
  rw [(heq.eventuallyEq_of_mem (hI.mem_nhds hx)).iteratedDeriv_eq n]
  exact hprod.2 n x hx

/-- Specialization of `logCompletelyMonotoneOn_one_div_of_completelyMonotoneOn_deriv` to `(0, ∞)`.
-/
theorem logCompletelyMonotoneOn_one_div_Ioi {f : ℝ → ℝ} (hpos : ∀ x > 0, 0 < f x)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf' : TauCeti.CompletelyMonotoneOn (deriv f) (Set.Ioi 0)) :
    LogCompletelyMonotoneOn (fun x ↦ 1 / f x) (Set.Ioi 0) :=
  logCompletelyMonotoneOn_one_div_of_completelyMonotoneOn_deriv isOpen_Ioi hpos hdiff hf'

/-! ### Section 2, Lemma 5: Kimberling's Super-Additivity Inequality -/

/-- **Kimberling's super-multiplicativity inequality**: if `f` is completely monotonic on `(0, ∞)`
and maps `(0, ∞)` into `(0, 1)`, then `f x * f y ≤ f (x + y)` for all `x > 0` and `y > 0`. -/
theorem kimberling_mul_le {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioi 0))
    (hmaps : ∀ x > 0, f x ∈ Set.Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x * f y ≤ f (x + y) := by
  have hf_ioi : TauCeti.IsCompletelyMonotoneOnIoi f :=
    completelyMonotoneOn_Ioi_iff_isCompletelyMonotoneOnIoi.mp hf
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hf_ioi
  have hmass_enn : μ Set.univ ≤ 1 := by
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
    have hε_anti : Antitone ε := fun m n hmn ↦ by dsimp [ε]; gcongr
    have hseq : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f (ε n))) Filter.atTop (𝓝 (μ Set.univ)) := by
      have h1 := TauCeti.tendsto_lintegral_ofReal_exp_mul (σ := μ) (q := fun _ ↦ (1 : ℝ))
        hε_anti tendsto_one_div_add_atTop_nhds_zero_nat aemeasurable_const
      simp only [mul_one, ENNReal.ofReal_one, lintegral_one] at h1
      refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      rw [hμ.eq_laplaceTransform (hε_pos n), TauCeti.laplaceTransform_apply,
        ofReal_integral_eq_lintegral_ofReal (hμ.integrable (hε_pos n))
          (.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact le_of_tendsto hseq (Eventually.of_forall fun n ↦
      ENNReal.ofReal_le_one.mpr (hmaps (ε n) (hε_pos n)).2.le)
  have hfin : IsFiniteMeasure μ := ⟨hmass_enn.trans_lt ENNReal.one_lt_top⟩
  have hmass_le : μ.real Set.univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass_enn)
  let ex : ℝ≥0 → ℝ := fun p ↦ Real.exp (-(x * (p : ℝ)))
  let ey : ℝ≥0 → ℝ := fun p ↦ Real.exp (-(y * (p : ℝ)))
  let exy : ℝ≥0 → ℝ := fun p ↦ Real.exp (-((x + y) * (p : ℝ)))
  have hex_eq : f x = ∫ p, ex p ∂μ := by
    rw [hμ.eq_laplaceTransform hx, TauCeti.laplaceTransform_apply]
  have hey_eq : f y = ∫ p, ey p ∂μ := by
    rw [hμ.eq_laplaceTransform hy, TauCeti.laplaceTransform_apply]
  have hexy_eq : f (x + y) = ∫ p, exy p ∂μ := by
    rw [hμ.eq_laplaceTransform (add_pos hx hy), TauCeti.laplaceTransform_apply]
  have hex_mul_ey (p : ℝ≥0) : ex p * ey p = exy p := by
    dsimp [ex, ey, exy]
    rw [← Real.exp_add]
    congr 1
    ring
  let K : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ (ex z.1 - ex z.2) * (ey z.1 - ey z.2)
  have hK_nonneg (z : ℝ≥0 × ℝ≥0) : 0 ≤ K z := by
    dsimp [K, ex, ey]
    rcases le_total (z.1 : ℝ) (z.2 : ℝ) with h12 | h21
    · have hx12 : Real.exp (-(x * (z.2 : ℝ))) ≤ Real.exp (-(x * (z.1 : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h12 hx.le))
      have hy12 : Real.exp (-(y * (z.2 : ℝ))) ≤ Real.exp (-(y * (z.1 : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h12 hy.le))
      exact mul_nonneg (sub_nonneg.mpr hx12) (sub_nonneg.mpr hy12)
    · have hx21 : Real.exp (-(x * (z.1 : ℝ))) ≤ Real.exp (-(x * (z.2 : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h21 hx.le))
      have hy21 : Real.exp (-(y * (z.1 : ℝ))) ≤ Real.exp (-(y * (z.2 : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h21 hy.le))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx21) (sub_nonpos.mpr hy21)
  have hint_11 : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ exy z.1 * (1 : ℝ)) (μ.prod μ) :=
    (hμ.integrable (add_pos hx hy)).mul_prod (integrable_const 1)
  have hint_12 : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ ex z.1 * ey z.2) (μ.prod μ) :=
    (hμ.integrable hx).mul_prod (hμ.integrable hy)
  have hint_21 : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ ey z.1 * ex z.2) (μ.prod μ) :=
    (hμ.integrable hy).mul_prod (hμ.integrable hx)
  have hint_22 : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ (1 : ℝ) * exy z.2) (μ.prod μ) :=
    (integrable_const 1).mul_prod (hμ.integrable (add_pos hx hy))
  have hK_expand (z : ℝ≥0 × ℝ≥0) :
      K z = (exy z.1 * (1 : ℝ) - ex z.1 * ey z.2) + ((1 : ℝ) * exy z.2 - ey z.1 * ex z.2) := by
    dsimp [K]
    rw [← hex_mul_ey z.1, ← hex_mul_ey z.2]
    ring
  have h0_le : 0 ≤ ∫ z, K z ∂(μ.prod μ) := integral_nonneg hK_nonneg
  have hint_sub1 : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ exy z.1 * (1 : ℝ) - ex z.1 * ey z.2)
      (μ.prod μ) := Integrable.sub hint_11 hint_12
  have hint_sub2 : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ (1 : ℝ) * exy z.2 - ey z.1 * ex z.2)
      (μ.prod μ) := Integrable.sub hint_22 hint_21
  have hK_eval : ∫ z, K z ∂(μ.prod μ) = 2 * (μ.real Set.univ * f (x + y) - f x * f y) := by
    have hcongr : ∫ z, K z ∂(μ.prod μ) =
        ∫ z, ((exy z.1 * (1 : ℝ) - ex z.1 * ey z.2) +
          ((1 : ℝ) * exy z.2 - ey z.1 * ex z.2)) ∂(μ.prod μ) :=
      integral_congr_ae (Eventually.of_forall hK_expand)
    rw [hcongr, integral_add hint_sub1 hint_sub2,
      integral_sub hint_11 hint_12, integral_sub hint_22 hint_21,
      integral_prod_mul exy (fun _ ↦ (1 : ℝ)), integral_prod_mul ex ey,
      integral_prod_mul (fun _ ↦ (1 : ℝ)) exy, integral_prod_mul ey ex,
      integral_const, smul_eq_mul, mul_one, ← hex_eq, ← hey_eq, ← hexy_eq]
    ring
  have hfxy_nonneg : 0 ≤ f (x + y) := (hmaps (x + y) (add_pos hx hy)).1.le
  nlinarith

/-- **Kimberling's logarithmic super-additivity inequality**: if `f` is completely monotonic on
`(0, ∞)` and maps `(0, ∞)` into `(0, 1)`, then
`Real.log (f x) + Real.log (f y) ≤ Real.log (f (x + y))` for all `x > 0` and `y > 0`. -/
theorem kimberling_log_superadditive {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioi 0))
    (hmaps : ∀ x > 0, f x ∈ Set.Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (f x) + Real.log (f y) ≤ Real.log (f (x + y)) := by
  have hfx : 0 < f x := (hmaps x hx).1
  have hfy : 0 < f y := (hmaps y hy).1
  have hfxy : 0 < f (x + y) := (hmaps (x + y) (add_pos hx hy)).1
  rw [← Real.log_mul hfx.ne' hfy.ne']
  exact (Real.log_le_log_iff (mul_pos hfx hfy) hfxy).mpr (kimberling_mul_le hf hmaps hx hy)

/-! ### Non-Vacuity Benchmark: `x ↦ Real.exp (-x)` on `(0, ∞)` -/

/-- The decaying exponential `x ↦ Real.exp (-x)` is strictly completely monotonic on `(0, ∞)`. -/
theorem strictlyCompletelyMonotoneOn_exp_neg_Ioi :
    StrictlyCompletelyMonotoneOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := by
  refine ⟨(Real.contDiff_exp.comp contDiff_neg).contDiffOn, fun n x _ ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ Real.exp (-t)) = fun t : ℝ ↦ Real.exp ((-1 : ℝ) * t) := by
    ext t; ring_nf
  rw [hfun, iteratedDeriv_exp_const_mul, ← mul_assoc, ← mul_pow]
  norm_num
  exact Real.exp_pos _

/-- The decaying exponential `x ↦ Real.exp (-x)` is logarithmically completely monotonic on
`(0, ∞)`. -/
theorem logCompletelyMonotoneOn_exp_neg_Ioi :
    LogCompletelyMonotoneOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := by
  refine ⟨fun x _ ↦ Real.exp_pos (-x), (Real.contDiff_exp.comp contDiff_neg).contDiffOn,
    fun n hn x _ ↦ ?_⟩
  have hlog : (fun t : ℝ ↦ Real.log (Real.exp (-t))) = fun t : ℝ ↦ -t :=
    funext fun t ↦ Real.log_exp (-t)
  rw [hlog]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [iteratedDeriv_one]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
    have h2 : iteratedDeriv (k + 2) (fun t : ℝ ↦ -t) x = 0 := by
      rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ',
        show deriv (fun t : ℝ ↦ -t) = fun _ : ℝ ↦ (-1 : ℝ) by ext t; simp,
        iteratedDeriv_const]
      simp
    simp [h2]

/-- Joint non-vacuity check instantiating `kimberling_mul_le` on `x ↦ Real.exp (-x)`. -/
theorem exp_neg_mul_le_exp_neg_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp (-x) * Real.exp (-y) ≤ Real.exp (-(x + y)) :=
  kimberling_mul_le
    (strictlyCompletelyMonotoneOn_exp_neg_Ioi.completelyMonotoneOn isOpen_Ioi)
    (fun t ht ↦ ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩)
    hx hy

end Papers.arxiv_1511_07156

end
