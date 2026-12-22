/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hilary Hunt, Hannah Keese, Anthony Licata,
   Kim Morrison, "Computing annular Khovanov homology", arXiv:1505.04484 (v1),
   https://arxiv.org/abs/1505.04484. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1505_04484.Specializations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-!
# The spectral sequence of the annular filtration

Let `C` be a `GradedFreePolyComplex K` over a field `K`. At `β = 1` the complex `C` computes
`C.EvalOneCohom`, which for the complex of an annular link diagram is Khovanov homology, and the
annular grading survives as an increasing filtration: `F_p` (`filtSubmodule`) is spanned by the
basis elements of annular degree at most `p`. The differential of `C` is homogeneous and `β` has
annular degree `2`, so an entry `c β^i` of the differential lowers the annular degree by `2i`
at `β = 1`. Hence `d F_p ⊆ F_p` (`evalOneLin_maps_filt`), and the part of `d` that preserves the
annular degree is the differential at `β = 0`.

The spectral sequence of this filtered complex goes from the homology at `β = 0` (sutured annular
Khovanov homology) to the homology at `β = 1` (Khovanov homology). This module constructs its
pages, proves that they are invariants of the homotopy type of `C`, and computes their dimensions
in terms of the triply graded vector spaces `W_i`, as stated after Theorem 1.5 at the end of
Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(arXiv:1505.04484v1).

## Construction of the pages

Fix a bidegree `(s, q)`. For `r ≥ 0` and a filtration degree `p` we use the usual explicit
description of the pages of the spectral sequence of a filtered complex:

* `Z_r^p = {v ∈ F_p : d v ∈ F_{p - r}}` (`spectralCycles`), the cochains of filtration degree
  `p` that are cocycles up to terms of filtration degree `p - r`;
* `B_r^p = d (Z_{r - 1}^{p + r - 1})` for `r ≥ 1` (`spectralBoundaries`), the coboundaries of
  cochains in homological degree `s - 1` that lie at most `r - 1` filtration steps higher;
* `E_r^p = Z_r^p / (Z_{r - 1}^{p - 1} + B_r^p)` for `r ≥ 1`, and `E_0^p = F_p / F_{p - 1}`
  (`SpectralPage`; the denominator is `spectralDenom`).

Only the pages are constructed, as finite dimensional vector spaces
`C.SpectralPage r s q p`; the differentials on the pages are not needed for the dimension count.

## Main results

* `Hom.spectralPageMap` and `HomotopyEquiv.spectralPageEquiv`: for `r ≥ 0` the page `E_{r + 1}`
  is functorial for graded chain maps and invariant under graded homotopy equivalence.
* `spectralPageDirectSumEquiv`: the pages are additive for direct sums.
* `finrank_spectralPage_elemZero` and `finrank_spectralPage_elemStep`: the pages of the summands
  `0 → K[β] → 0` and `0 → K[β] --(β^k)--> K[β] → 0`.
* `finrank_spectralPage_eq_dimW`: for `j = r + 1 ≥ 1`,
  `dim E_j^{s, q, p} = dim W_0^{s, q, p} +
  ∑_{2k ≥ j} (dim W_k^{s, q, p} + dim W_k^{s - 1, q, p + 2k})`.
  For `j = 1` the right hand side is the dimension of the homology at `β = 0` given by
  Theorem 1.5.

## Idea of the proofs

A chain map `f` preserves the filtration and commutes with `d`, so it preserves `Z_r^p` and
`B_r^p`. If `h` is a homotopy from `f` to `g` and `y ∈ Z_{r + 1}^p`, then
`f y - g y = d (h y) + h (d y)` with `d (h y) ∈ B_{r + 1}^p` and `h (d y) ∈ Z_r^{p - 1}`, so `f`
and `g` induce the same map on `E_{r + 1}`.

For the dimension formula it then suffices, as in the paper, to treat a single summand. For
`0 → K[β] --(β^k)--> K[β] → 0` with generators `x` in annular degree `a₀` and `y = d x` in annular
degree `a₀ - 2k`, a multiple of `x` lies in `Z_r^p` exactly when `a₀ ≤ p` and `a₀ - 2k ≤ p - r`,
and a multiple of `y` lies in `B_{r + 1}^p` exactly when `a₀ - 2k ≤ p` and `a₀ ≤ p + r`. Hence
the classes of `x` in filtration degree `a₀` and of `y` in filtration degree `a₀ - 2k` are
nonzero on the page `E_j` exactly when `j ≤ 2k`. In each case the cochain group has dimension at
most one, and the page is read off from these membership conditions by
`finrank_spectralPage_of_dichotomy`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484.GradedFreePolyComplex

open Polynomial Matrix

section SpectralSequence

variable {K : Type} [Field K]

/-! ### The annular filtration and the pages -/

/-- Increasing annular filtration `F_p` on the `β = 1` specialization: cochains supported on
basis elements with `aDeg ≤ p`. -/
def filtSubmodule (C : GradedFreePolyComplex K) (s q p : ℤ) :
    Submodule K (C.EvalOneGroup s q) where
  carrier := {v | ∀ b : C.BidegIdx s q, v b ≠ 0 → C.aDeg b.val ≤ p}
  add_mem' {u v} hu hv b hne := by
    by_cases h1 : u b = 0
    · rw [Pi.add_apply, h1, zero_add] at hne
      exact hv b hne
    · exact hu b h1
  zero_mem' b hne := (hne rfl).elim
  smul_mem' c {v} hv b hne := hv b (right_ne_zero_of_mul hne)

/-- The filtration is increasing: `F_p ⊆ F_{p'}` for `p ≤ p'`. -/
private lemma mem_filtSubmodule_of_le (C : GradedFreePolyComplex K) {s q p p' : ℤ}
    {v : C.EvalOneGroup s q} (hv : v ∈ C.filtSubmodule s q p) (hp : p ≤ p') :
    v ∈ C.filtSubmodule s q p' :=
  fun b hne => (hv b hne).trans hp

/-- A homogeneous matrix preserves the annular filtration at `β = 1`: an entry `c β^i` lowers
the annular degree by `2i`. -/
theorem evalOneLin_maps_filt {C₁ C₂ : GradedFreePolyComplex K}
    {M : Matrix C₂.Basis C₁.Basis K[X]} (s₂ s₁ q p : ℤ)
    (hM : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (M b₂ b₁))
    {v : C₁.EvalOneGroup s₁ q} (hv : v ∈ C₁.filtSubmodule s₁ q p) :
    evalOneLin M s₂ s₁ q v ∈ C₂.filtSubmodule s₂ q p := by
  intro b₂ hne
  -- Some term `(M b₂ b₁)(1) * v b₁` of the matrix-vector product is nonzero.
  dsimp only [evalOneLin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalOneMat,
    Matrix.of_apply] at hne
  obtain ⟨b₁, -, hb₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hM0 : M b₂.val b₁.val ≠ 0 := fun h0 => hb₁ (by simp [h0])
  have hdeg := (hM b₂.val b₁.val).deg_of_ne_zero hM0
  have hle := hv b₁ (right_ne_zero_of_mul hb₁)
  omega

/-- `r`-cycles `Z_r^{s, q, p} = {v ∈ F_p : d v ∈ F_{p - r}}`. -/
def spectralCycles (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    Submodule K (C.EvalOneGroup s q) :=
  C.filtSubmodule s q p ⊓ (C.filtSubmodule (s + 1) q (p - (r : ℤ))).comap (C.evalOneD s q)

/-- `r`-boundaries `B_r^{s, q, p} = d(Z_{r-1}^{s-1, q, p + r - 1})` (for `r ≥ 1`,
and `⊥` at `r = 0`). -/
def spectralBoundaries (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    Submodule K (C.EvalOneGroup s q) :=
  match r with
  | 0 => ⊥
  | r' + 1 =>
    (C.spectralCycles r' (s - 1) q (p + (r' : ℤ))).map (C.evalOneDPrev s q)

/-- Denominator `Z_{r-1}^{s, q, p - 1} + B_r^{s, q, p}` inside `Z_r^{s, q, p}` (for `r ≥ 1`),
and `F_{p - 1}` inside `Z_0^{s, q, p}` at `r = 0`. -/
def spectralDenom (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    Submodule K (C.spectralCycles r s q p) :=
  match r with
  | 0 => (C.filtSubmodule s q (p - 1)).comap (C.spectralCycles 0 s q p).subtype
  | r' + 1 =>
    (C.spectralCycles r' s q (p - 1) ⊔ C.spectralBoundaries (r' + 1) s q p).comap
      (C.spectralCycles (r' + 1) s q p).subtype

/-- Spectral sequence page `E_r^{s, q, p}(C)` as a finite-dimensional `K`-vector space. -/
def SpectralPage (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) : Type :=
  C.spectralCycles r s q p ⧸ C.spectralDenom r s q p

instance (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    AddCommGroup (C.SpectralPage r s q p) :=
  inferInstanceAs (AddCommGroup (C.spectralCycles r s q p ⧸ C.spectralDenom r s q p))

instance (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    Module K (C.SpectralPage r s q p) :=
  inferInstanceAs (Module K (C.spectralCycles r s q p ⧸ C.spectralDenom r s q p))

instance (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    Module.Finite K (C.SpectralPage r s q p) :=
  Module.Finite.of_surjective (C.spectralDenom r s q p).mkQ (Submodule.mkQ_surjective _)

/-! ### Functoriality and homotopy invariance -/

/-- A chain map sends `Z_r^p` to `Z_r^p`. -/
private lemma Hom.evalOneLin_mem_spectralCycles {C₁ C₂ : GradedFreePolyComplex K}
    (f : Hom C₁ C₂) (r : ℕ) (s q p : ℤ) {v : C₁.EvalOneGroup s q}
    (hv : v ∈ C₁.spectralCycles r s q p) :
    evalOneLin f.mat s s q v ∈ C₂.spectralCycles r s q p := by
  refine ⟨evalOneLin_maps_filt s s q p f.homog hv.left, ?_⟩
  -- The second condition says that the differential of the image lies in `F_{p - r}`.
  change C₂.evalOneD s q (evalOneLin f.mat s s q v) ∈ C₂.filtSubmodule (s + 1) q (p - (r : ℤ))
  rw [f.evalOneD_evalOneLin]
  exact evalOneLin_maps_filt (s + 1) (s + 1) q (p - (r : ℤ)) f.homog hv.right

/-- A chain map sends `B_{r + 1}^p` to `B_{r + 1}^p`. -/
private lemma Hom.evalOneLin_mem_spectralBoundaries {C₁ C₂ : GradedFreePolyComplex K}
    (f : Hom C₁ C₂) (r : ℕ) (s q p : ℤ) {v : C₁.EvalOneGroup s q}
    (hv : v ∈ C₁.spectralBoundaries (r + 1) s q p) :
    evalOneLin f.mat s s q v ∈ C₂.spectralBoundaries (r + 1) s q p := by
  obtain ⟨u, hu, rfl⟩ := hv
  exact ⟨evalOneLin f.mat (s - 1) (s - 1) q u,
    f.evalOneLin_mem_spectralCycles r (s - 1) q (p + (r : ℤ)) hu, f.evalOneDPrev_evalOneLin s q u⟩

/-- Map induced on the page `E_{r + 1}` by a graded chain map. -/
def Hom.spectralPageMap {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) (r : ℕ) (s q p : ℤ) :
    C₁.SpectralPage (r + 1) s q p →ₗ[K] C₂.SpectralPage (r + 1) s q p :=
  Submodule.mapQ (C₁.spectralDenom (r + 1) s q p) (C₂.spectralDenom (r + 1) s q p)
    (LinearMap.codRestrict (C₂.spectralCycles (r + 1) s q p)
      ((evalOneLin f.mat s s q).comp (C₁.spectralCycles (r + 1) s q p).subtype) fun x =>
        f.evalOneLin_mem_spectralCycles (r + 1) s q p x.property)
    (by
      rintro ⟨x, hx⟩ hmem
      -- Membership in the denominators is membership of the cochains in `Z_r^{p-1} + B_{r+1}^p`.
      change x ∈ C₁.spectralCycles r s q (p - 1) ⊔ C₁.spectralBoundaries (r + 1) s q p at hmem
      -- The cycle `x` is sent to `f x`.
      change evalOneLin f.mat s s q x ∈
        C₂.spectralCycles r s q (p - 1) ⊔ C₂.spectralBoundaries (r + 1) s q p
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
      rw [map_add]
      exact Submodule.add_mem_sup (f.evalOneLin_mem_spectralCycles r s q (p - 1) hy)
        (f.evalOneLin_mem_spectralBoundaries r s q p hz))

/-- The identity chain map induces the identity on every page `E_{r + 1}`. -/
theorem Hom.spectralPageMap_id (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    (Hom.id C).spectralPageMap r s q p = LinearMap.id := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun (Hom.evalOneLin_id C s q) y.val

/-- The maps induced on the pages `E_{r + 1}` are compatible with composition of chain maps. -/
theorem Hom.spectralPageMap_comp {C₁ C₂ C₃ : GradedFreePolyComplex K}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) (r : ℕ) (s q p : ℤ) :
    (g.comp f).spectralPageMap r s q p =
      (g.spectralPageMap r s q p).comp (f.spectralPageMap r s q p) := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun (Hom.evalOneLin_comp g f s q) y.val

/-- Graded chain homotopic maps induce equal maps on `E_{r+1}` for every `r ≥ 0`. -/
theorem Homotopy.spectralPageMap_eq {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (h : Homotopy f g) (r : ℕ) (s q p : ℤ) :
    f.spectralPageMap r s q p = g.spectralPageMap r s q p := by
  apply LinearMap.ext; intro x
  induction x using Quotient.inductionOn' with
  | h y =>
    -- The class of `y` is sent to the class of the image of `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    -- The two images of `y` differ by `f y - g y`, which must lie in `Z_r^{p-1} + B_{r+1}^p`.
    change evalOneLin f.mat s s q y.val - evalOneLin g.mat s s q y.val ∈
      C₂.spectralCycles r s q (p - 1) ⊔ C₂.spectralBoundaries (r + 1) s q p
    rw [h.evalOneLin_sub, sup_comm]
    refine Submodule.add_mem_sup ?_ ?_
    · -- `d (h y) ∈ B_{r + 1}^p`, because `h y ∈ F_p ⊆ F_{p + r}` and `d (h y) ∈ F_p`.
      have hhy : evalOneLin h.mat (s - 1) s q y.val ∈ C₂.filtSubmodule (s - 1) q p :=
        evalOneLin_maps_filt (s - 1) s q p h.homog y.property.left
      have hdhy : C₂.evalOneD (s - 1) q (evalOneLin h.mat (s - 1) s q y.val) ∈
          C₂.filtSubmodule (s - 1 + 1) q p :=
        evalOneLin_maps_filt (s - 1 + 1) (s - 1) q p C₂.d_homog hhy
      exact ⟨evalOneLin h.mat (s - 1) s q y.val,
        ⟨mem_filtSubmodule_of_le C₂ hhy (by omega), mem_filtSubmodule_of_le C₂ hdhy (by omega)⟩,
        rfl⟩
    · -- `h (d y) ∈ Z_r^{p - 1}`, because `d y ∈ F_{p - r - 1}`.
      have hdy : C₁.evalOneD s q y.val ∈ C₁.filtSubmodule (s + 1) q (p - ((r + 1 : ℕ) : ℤ)) :=
        y.property.right
      have hhd : evalOneLin h.mat s (s + 1) q (C₁.evalOneD s q y.val) ∈
          C₂.filtSubmodule s q (p - ((r + 1 : ℕ) : ℤ)) :=
        evalOneLin_maps_filt s (s + 1) q _ h.homog hdy
      have hdhd : C₂.evalOneD s q (evalOneLin h.mat s (s + 1) q (C₁.evalOneD s q y.val)) ∈
          C₂.filtSubmodule (s + 1) q (p - ((r + 1 : ℕ) : ℤ)) :=
        evalOneLin_maps_filt (s + 1) s q _ C₂.d_homog hhd
      exact ⟨mem_filtSubmodule_of_le C₂ hhd (by omega),
        mem_filtSubmodule_of_le C₂ hdhd (by omega)⟩

/-- Graded homotopy equivalence induces an isomorphism on every spectral sequence page
`E_{r+1}` (`r ≥ 0`). -/
def HomotopyEquiv.spectralPageEquiv {C₁ C₂ : GradedFreePolyComplex K} (e : HomotopyEquiv C₁ C₂)
    (r : ℕ) (s q p : ℤ) :
    C₁.SpectralPage (r + 1) s q p ≃ₗ[K] C₂.SpectralPage (r + 1) s q p :=
  LinearEquiv.ofLinearMap (e.hom.spectralPageMap r s q p) (e.inv.spectralPageMap r s q p)
    (by rw [← Hom.spectralPageMap_comp, e.rightInv.spectralPageMap_eq, Hom.spectralPageMap_id])
    (by rw [← Hom.spectralPageMap_comp, e.leftInv.spectralPageMap_eq, Hom.spectralPageMap_id])

/-! ### Direct sums -/

/-- A cochain of `C₁ ⊕ C₂` lies in `F_p` exactly when both of its components do. -/
private lemma spectralDirectSum_mem_filt (C₁ C₂ : GradedFreePolyComplex K) (t q p' : ℤ)
    (v : (C₁.directSum C₂).EvalOneGroup t q) :
    v ∈ (C₁.directSum C₂).filtSubmodule t q p' ↔
      (evalOneDirectSumGroupEquiv C₁ C₂ t q v).fst ∈ C₁.filtSubmodule t q p' ∧
      (evalOneDirectSumGroupEquiv C₁ C₂ t q v).snd ∈ C₂.filtSubmodule t q p' := by
  constructor
  · intro hv
    exact ⟨fun b hne => hv ⟨Sum.inl b.val, b.property⟩ hne,
      fun b hne => hv ⟨Sum.inr b.val, b.property⟩ hne⟩
  · rintro ⟨h1, h2⟩ ⟨b, hb⟩ hne
    cases b with
    | inl b₁ => exact h1 ⟨b₁, hb⟩ hne
    | inr b₂ => exact h2 ⟨b₂, hb⟩ hne

/-- A cochain of `C₁ ⊕ C₂` lies in `Z_r^p` exactly when both of its components do. -/
private lemma spectralDirectSum_mem_cycles (C₁ C₂ : GradedFreePolyComplex K) (r' : ℕ) (t q p' : ℤ)
    (v : (C₁.directSum C₂).EvalOneGroup t q) :
    v ∈ (C₁.directSum C₂).spectralCycles r' t q p' ↔
      (evalOneDirectSumGroupEquiv C₁ C₂ t q v).fst ∈ C₁.spectralCycles r' t q p' ∧
      (evalOneDirectSumGroupEquiv C₁ C₂ t q v).snd ∈ C₂.spectralCycles r' t q p' := by
  simp only [spectralCycles, Submodule.mem_inf, Submodule.mem_comap, spectralDirectSum_mem_filt,
    evalOneD, evalOneDirectSum_evalOneLin]
  tauto

/-- A cochain of `C₁ ⊕ C₂` lies in `B_{r + 1}^p` exactly when both of its components do. -/
private lemma spectralDirectSum_mem_boundaries (C₁ C₂ : GradedFreePolyComplex K) (r : ℕ)
    (s q p : ℤ) (v : (C₁.directSum C₂).EvalOneGroup s q) :
    v ∈ (C₁.directSum C₂).spectralBoundaries (r + 1) s q p ↔
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).fst ∈ C₁.spectralBoundaries (r + 1) s q p ∧
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).snd ∈ C₂.spectralBoundaries (r + 1) s q p := by
  let pe := fun t => evalOneDirectSumGroupEquiv C₁ C₂ t q
  simp only [spectralBoundaries, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := (spectralDirectSum_mem_cycles C₁ C₂ r (s - 1) q (p + (r : ℤ)) u).mp hu
    have hd := evalOneDirectSum_evalOneLin C₁ C₂ s (s - 1) q u
    exact ⟨⟨(pe (s - 1) u).fst, hu'.left, (Prod.ext_iff.mp hd).left.symm⟩,
           ⟨(pe (s - 1) u).snd, hu'.right, (Prod.ext_iff.mp hd).right.symm⟩⟩
  · rintro ⟨⟨u₁, hu₁, he₁⟩, ⟨u₂, hu₂, he₂⟩⟩
    refine ⟨(pe (s - 1)).symm (u₁, u₂),
      (spectralDirectSum_mem_cycles C₁ C₂ r (s - 1) q (p + (r : ℤ)) _).mpr
        (by simp [pe, hu₁, hu₂]), ?_⟩
    apply (pe s).injective
    dsimp only [evalOneDPrev, pe]
    rw [evalOneDirectSum_evalOneLin]
    simp only [LinearEquiv.apply_symm_apply]
    exact Prod.ext he₁ he₂

/-- A cochain of `C₁ ⊕ C₂` lies in the denominator `Z_r^{p - 1} + B_{r + 1}^p` of the page
`E_{r + 1}` exactly when both of its components do. -/
private lemma spectralDirectSum_mem_denom (C₁ C₂ : GradedFreePolyComplex K) (r : ℕ)
    (s q p : ℤ) (v : (C₁.directSum C₂).EvalOneGroup s q) :
    v ∈ (C₁.directSum C₂).spectralCycles r s q (p - 1) ⊔
        (C₁.directSum C₂).spectralBoundaries (r + 1) s q p ↔
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).fst ∈
        C₁.spectralCycles r s q (p - 1) ⊔ C₁.spectralBoundaries (r + 1) s q p ∧
      (evalOneDirectSumGroupEquiv C₁ C₂ s q v).snd ∈
        C₂.spectralCycles r s q (p - 1) ⊔ C₂.spectralBoundaries (r + 1) s q p := by
  simp only [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    have hy' := (spectralDirectSum_mem_cycles C₁ C₂ r s q (p - 1) y).mp hy
    have hz' := (spectralDirectSum_mem_boundaries C₁ C₂ r s q p z).mp hz
    rw [map_add]
    exact ⟨⟨_, hy'.left, _, hz'.left, rfl⟩, ⟨_, hy'.right, _, hz'.right, rfl⟩⟩
  · rintro ⟨⟨y₁, hy₁, z₁, hz₁, h1⟩, ⟨y₂, hy₂, z₂, hz₂, h2⟩⟩
    refine ⟨(evalOneDirectSumGroupEquiv C₁ C₂ s q).symm (y₁, y₂),
      (spectralDirectSum_mem_cycles C₁ C₂ r s q (p - 1) _).mpr (by simp [hy₁, hy₂]),
      (evalOneDirectSumGroupEquiv C₁ C₂ s q).symm (z₁, z₂),
      (spectralDirectSum_mem_boundaries C₁ C₂ r s q p _).mpr (by simp [hz₁, hz₂]), ?_⟩
    apply (evalOneDirectSumGroupEquiv C₁ C₂ s q).injective
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext h1 h2

/-- Direct sum splitting of spectral sequence page `E_{r+1}`. -/
def spectralPageDirectSumEquiv (C₁ C₂ : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    (C₁.directSum C₂).SpectralPage (r + 1) s q p ≃ₗ[K]
      C₁.SpectralPage (r + 1) s q p × C₂.SpectralPage (r + 1) s q p := by
  let pe := fun t => evalOneDirectSumGroupEquiv C₁ C₂ t q
  have hZ := fun r' t p' v => spectralDirectSum_mem_cycles C₁ C₂ r' t q p' v
  -- The cycles `Z_{r + 1}^p` of the direct sum are the pairs of cycles.
  let cycEquiv : (C₁.directSum C₂).spectralCycles (r + 1) s q p ≃ₗ[K]
      C₁.spectralCycles (r + 1) s q p × C₂.spectralCycles (r + 1) s q p :=
    { toFun := fun v =>
        (⟨(pe s v.val).fst, ((hZ (r + 1) s p v.val).mp v.property).left⟩,
         ⟨(pe s v.val).snd, ((hZ (r + 1) s p v.val).mp v.property).right⟩)
      invFun := fun x =>
        ⟨(pe s).symm (x.fst.val, x.snd.val),
         (hZ (r + 1) s p _).mpr (by simp [pe, x.fst.property, x.snd.property])⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun ⟨p₁, p₂⟩ => by ext <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Under this identification the denominators are the pairs of elements of the denominators.
  have hmap : ((C₁.directSum C₂).spectralDenom (r + 1) s q p).map cycEquiv.toLinearMap =
      (C₁.spectralDenom (r + 1) s q p).prod (C₂.spectralDenom (r + 1) s q p) :=
    map_equiv_eq_prod cycEquiv fun v => spectralDirectSum_mem_denom C₁ C₂ r s q p v.val
  exact (Submodule.Quotient.equiv _ _ cycEquiv hmap).trans
    (quotProdEquivProdQuot (C₁.spectralDenom (r + 1) s q p)
      (C₂.spectralDenom (r + 1) s q p))

/-! ### Computing a page from membership conditions -/

/-- A page vanishes when zero is its only cycle. -/
private lemma finrank_spectralPage_eq_zero_of_cycles (C : GradedFreePolyComplex K) (r : ℕ)
    (s q p : ℤ) (h : ∀ v ∈ C.spectralCycles r s q p, v = 0) :
    Module.finrank K (C.SpectralPage r s q p) = 0 := by
  have : Subsingleton (C.spectralCycles r s q p) :=
    ⟨fun x y => Subtype.ext ((h x x.property).trans (h y y.property).symm)⟩
  have : Subsingleton (C.SpectralPage r s q p) := subsingleton_quotient_of_subsingleton _
  exact Module.finrank_zero_of_subsingleton

/-- A page vanishes in a bidegree without basis elements. -/
private lemma finrank_spectralPage_eq_zero_of_isEmpty (C : GradedFreePolyComplex K) (r : ℕ)
    (s q p : ℤ) (h : IsEmpty (C.BidegIdx s q)) :
    Module.finrank K (C.SpectralPage r s q p) = 0 :=
  finrank_spectralPage_eq_zero_of_cycles C r s q p fun _ _ => funext fun b => h.elim b

/-- The page `E_{r + 1}` vanishes when every cycle lies in the denominator. -/
private lemma finrank_spectralPage_eq_zero_of_denom (C : GradedFreePolyComplex K) (r : ℕ)
    (s q p : ℤ)
    (h : ∀ v ∈ C.spectralCycles (r + 1) s q p,
      v ∈ C.spectralCycles r s q (p - 1) ⊔ C.spectralBoundaries (r + 1) s q p) :
    Module.finrank K (C.SpectralPage (r + 1) s q p) = 0 := by
  have hD : C.spectralDenom (r + 1) s q p = ⊤ := eq_top_iff.mpr fun v _ => h v.val v.property
  have : Subsingleton (C.SpectralPage (r + 1) s q p) :=
    Submodule.Quotient.subsingleton_iff.mpr hD
  exact Module.finrank_zero_of_subsingleton

/-- The page `E_{r + 1}` is the whole cochain group when every cochain is a cycle and the
denominator is zero. -/
private lemma finrank_spectralPage_eq_card (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ)
    (hZ : ∀ v, v ∈ C.spectralCycles (r + 1) s q p)
    (hD : ∀ v ∈ C.spectralCycles r s q (p - 1) ⊔ C.spectralBoundaries (r + 1) s q p, v = 0) :
    Module.finrank K (C.SpectralPage (r + 1) s q p) = Fintype.card (C.BidegIdx s q) := by
  have hZtop : C.spectralCycles (r + 1) s q p = ⊤ := eq_top_iff.mpr fun v _ => hZ v
  have hDbot : C.spectralDenom (r + 1) s q p = ⊥ :=
    eq_bot_iff.mpr fun v hv => (Submodule.mem_bot K).mpr (Subtype.ext (hD v.val hv))
  exact (LinearEquiv.finrank_eq ((Submodule.quotEquivOfEqBot _ hDbot).trans
    ((LinearEquiv.ofEq _ _ hZtop).trans Submodule.topEquiv))).trans
    (Module.finrank_fintype_fun_eq_card K)

/-- Suppose that in bidegree `(s, q)` the spaces `Z_{r + 1}^p`, `Z_r^{p - 1}` and `B_{r + 1}^p`
are each either zero or everything, according to conditions `PZ`, `PZ'` and `PB`. Then the page
`E_{r + 1}^p` is the whole cochain group when `PZ` holds and `PZ'`, `PB` fail, and it is zero
otherwise. This applies to the elementary summands, whose cochain groups have dimension at most
one. -/
private lemma finrank_spectralPage_of_dichotomy (C : GradedFreePolyComplex K) (r : ℕ)
    (s q p : ℤ) {PZ PZ' PB : Prop} [Decidable (PZ ∧ ¬PZ' ∧ ¬PB)]
    (hZ : ∀ v, v ∈ C.spectralCycles (r + 1) s q p ↔ v = 0 ∨ PZ)
    (hZ' : ∀ v, v ∈ C.spectralCycles r s q (p - 1) ↔ v = 0 ∨ PZ')
    (hB : ∀ v, v ∈ C.spectralBoundaries (r + 1) s q p ↔ v = 0 ∨ PB) :
    Module.finrank K (C.SpectralPage (r + 1) s q p) =
      if PZ ∧ ¬PZ' ∧ ¬PB then Fintype.card (C.BidegIdx s q) else 0 := by
  split_ifs with h
  · -- Every cochain is a cycle, and the denominator is zero.
    obtain ⟨hPZ, hPZ', hPB⟩ := h
    refine finrank_spectralPage_eq_card C r s q p (fun v => (hZ v).mpr (Or.inr hPZ))
      fun v hv => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    rw [((hZ' y).mp hy).resolve_right hPZ', ((hB z).mp hz).resolve_right hPB, add_zero]
  · by_cases hPZ : PZ
    · -- Every cochain lies in the denominator.
      refine finrank_spectralPage_eq_zero_of_denom C r s q p fun v _ => ?_
      by_cases hPZ' : PZ'
      · exact Submodule.mem_sup_left ((hZ' v).mpr (Or.inr hPZ'))
      · exact Submodule.mem_sup_right
          ((hB v).mpr (Or.inr (not_not.mp fun hPB => h ⟨hPZ, hPZ', hPB⟩)))
    · -- Zero is the only cycle.
      exact finrank_spectralPage_eq_zero_of_cycles C (r + 1) s q p fun v hv =>
        ((hZ v).mp hv).resolve_right hPZ

/-! ### The pages of the elementary summands -/

/-- The pages of the zero complex vanish. -/
theorem finrank_spectralPage_zeroComplex (r : ℕ) (s q p : ℤ) :
    Module.finrank K ((zeroComplex (K := K)).SpectralPage (r + 1) s q p) = 0 :=
  finrank_spectralPage_eq_zero_of_isEmpty _ (r + 1) s q p ⟨fun x => PEmpty.elim x.val⟩

/-- For the summand `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)`, a nonzero cochain lies in
`Z_r^p` exactly when `a₀ ≤ p`. -/
private lemma elemZero_mem_spectralCycles (s₀ q₀ a₀ : ℤ) (r : ℕ) (s q p : ℤ)
    (v : (elemZero (K := K) s₀ q₀ a₀).EvalOneGroup s q) :
    v ∈ (elemZero (K := K) s₀ q₀ a₀).spectralCycles r s q p ↔ v = 0 ∨ a₀ ≤ p := by
  constructor
  · rintro ⟨hv, -⟩
    refine or_iff_not_imp_left.mpr fun hne => ?_
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact hv b hb
  · rintro (rfl | ha)
    · exact Submodule.zero_mem _
    · -- The differential of this summand is zero.
      have hd : (elemZero (K := K) s₀ q₀ a₀).evalOneD s q = 0 := evalOneLin_zero _ _ _ _ _
      rw [spectralCycles, Submodule.mem_inf, Submodule.mem_comap, hd, LinearMap.zero_apply]
      exact ⟨fun _ _ => ha, Submodule.zero_mem _⟩

/-- For the summand `0 → K[β] → 0` the spaces `B_{r + 1}^p` are zero. -/
private lemma elemZero_mem_spectralBoundaries (s₀ q₀ a₀ : ℤ) (r : ℕ) (s q p : ℤ)
    (v : (elemZero (K := K) s₀ q₀ a₀).EvalOneGroup s q) :
    v ∈ (elemZero (K := K) s₀ q₀ a₀).spectralBoundaries (r + 1) s q p ↔ v = 0 := by
  have hd : (elemZero (K := K) s₀ q₀ a₀).evalOneDPrev s q = 0 := evalOneLin_zero _ _ _ _ _
  constructor
  · rintro ⟨u, -, rfl⟩
    rw [hd, LinearMap.zero_apply]
  · rintro rfl
    exact Submodule.zero_mem _

/-- The summand `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)` contributes a copy of `K` in
tridegree `(s₀, q₀, a₀)` to every page `E_{r + 1}`. -/
theorem finrank_spectralPage_elemZero (s₀ q₀ a₀ : ℤ) (r : ℕ) (s q p : ℤ) :
    Module.finrank K ((elemZero (K := K) s₀ q₀ a₀).SpectralPage (r + 1) s q p) =
      if s = s₀ ∧ q = q₀ ∧ p = a₀ then 1 else 0 := by
  by_cases hsq : s₀ = s ∧ q₀ = q
  · obtain ⟨rfl, rfl⟩ := hsq
    have : Unique ((elemZero (K := K) s₀ q₀ a₀).BidegIdx s₀ q₀) :=
      ⟨⟨⟨(), rfl, rfl⟩⟩, fun _ => Subtype.ext rfl⟩
    rw [finrank_spectralPage_of_dichotomy _ r s₀ q₀ p
      (elemZero_mem_spectralCycles s₀ q₀ a₀ (r + 1) s₀ q₀ p)
      (elemZero_mem_spectralCycles s₀ q₀ a₀ r s₀ q₀ (p - 1))
      (fun v => (elemZero_mem_spectralBoundaries s₀ q₀ a₀ r s₀ q₀ p v).trans
        (or_iff_left not_false).symm), Fintype.card_unique]
    simp only [not_false_eq_true, and_true, true_and]
    split_ifs <;> omega
  · rw [finrank_spectralPage_eq_zero_of_isEmpty _ (r + 1) s q p
      ⟨fun ⟨_, h1, h2⟩ => hsq ⟨h1, h2⟩⟩]
    split_ifs <;> omega

/-- For the summand `0 → K[β] --(β^k)--> K[β] → 0`, a nonzero cochain in the homological degree
`s₀` of the source generator lies in `Z_r^p` exactly when `a₀ ≤ p` and `a₀ - 2 k ≤ p - r`. -/
private lemma elemStep_mem_cycles_base (s₀ q₀ a₀ : ℤ) (k r' : ℕ) {q : ℤ} (hq : q = q₀) (p' : ℤ)
    (v : (elemStep (K := K) s₀ q₀ a₀ k).EvalOneGroup s₀ q) :
    v ∈ (elemStep (K := K) s₀ q₀ a₀ k).spectralCycles r' s₀ q p' ↔
      v = 0 ∨ (a₀ ≤ p' ∧ a₀ - 2 * (k : ℤ) ≤ p' - (r' : ℤ)) := by
  let E := elemStep (K := K) s₀ q₀ a₀ k
  constructor
  · rintro ⟨h1, h2⟩
    refine or_iff_not_imp_left.mpr fun hv => ?_
    -- A nonzero cochain is nonzero on the source generator, and so is its differential on the
    -- target generator.
    have hne : v ⟨false, rfl, hq.symm⟩ ≠ 0 := by
      intro h0; apply hv; funext ⟨b, hb⟩
      cases b with
      | false => exact h0
      | true => simp only [elemStep, Bool.cond_true] at hb; omega
    have hne2 : E.evalOneD s₀ q v ⟨true, rfl, hq.symm⟩ ≠ 0 := fun h0 =>
      hne ((elemStep_evalOneLin_apply s₀ q₀ a₀ k v ⟨rfl, hq.symm⟩ ⟨rfl, hq.symm⟩).symm.trans h0)
    exact ⟨h1 ⟨false, rfl, hq.symm⟩ hne, h2 ⟨true, rfl, hq.symm⟩ hne2⟩
  · rintro (rfl | ⟨ha1, ha2⟩)
    · exact Submodule.zero_mem _
    · refine ⟨fun ⟨b, hb⟩ _ => ?_, fun ⟨b, hb⟩ _ => ?_⟩
      · cases b with
        | false => exact ha1
        | true => simp only [elemStep, Bool.cond_true] at hb; omega
      · cases b with
        | false => simp only [elemStep, Bool.cond_false] at hb; omega
        | true => exact ha2

/-- For the summand `0 → K[β] --(β^k)--> K[β] → 0` the spaces `B_{r + 1}^p` are zero in the
homological degree `s₀` of the source generator, because the summand is zero in degree
`s₀ - 1`. -/
private lemma elemStep_mem_boundaries_base (s₀ q₀ a₀ : ℤ) (k r : ℕ) (q p : ℤ)
    (v : (elemStep (K := K) s₀ q₀ a₀ k).EvalOneGroup s₀ q) :
    v ∈ (elemStep (K := K) s₀ q₀ a₀ k).spectralBoundaries (r + 1) s₀ q p ↔ v = 0 := by
  constructor
  · rintro ⟨u, -, rfl⟩
    have hu : u = 0 := by
      funext ⟨b, hb⟩
      cases b <;> simp only [elemStep, Bool.cond_true, Bool.cond_false] at hb <;> omega
    rw [hu, map_zero]
  · rintro rfl
    exact Submodule.zero_mem _

/-- The class of the source generator of `0 → K[β] --(β^k)--> K[β] → 0` is nonzero on `E_{r + 1}`
exactly in filtration degree `a₀` and for `r + 1 ≤ 2 k`. -/
private lemma finrank_spectralPage_elemStep_base (s₀ q₀ a₀ : ℤ) (k r : ℕ) {q : ℤ} (hq : q = q₀)
    (p : ℤ) :
    Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).SpectralPage (r + 1) s₀ q p) =
      if r + 1 ≤ 2 * k then (if p = a₀ then 1 else 0) else 0 := by
  have : Unique ((elemStep (K := K) s₀ q₀ a₀ k).BidegIdx s₀ q) :=
    ⟨⟨⟨false, rfl, hq.symm⟩⟩, fun ⟨b, hb⟩ => by
      cases b with
      | false => rfl
      | true => simp only [elemStep, Bool.cond_true] at hb; omega⟩
  rw [finrank_spectralPage_of_dichotomy _ r s₀ q p
    (elemStep_mem_cycles_base s₀ q₀ a₀ k (r + 1) hq p)
    (elemStep_mem_cycles_base s₀ q₀ a₀ k r hq (p - 1))
    (fun v => (elemStep_mem_boundaries_base s₀ q₀ a₀ k r q p v).trans
      (or_iff_left not_false).symm), Fintype.card_unique]
  simp only [not_false_eq_true, and_true]
  split_ifs <;> omega

/-- For the summand `0 → K[β] --(β^k)--> K[β] → 0`, a nonzero cochain in the homological degree
`s₀ + 1` of the target generator lies in `Z_r^p` exactly when `a₀ - 2 k ≤ p`. -/
private lemma elemStep_mem_cycles_succ (s₀ q₀ a₀ : ℤ) (k r' : ℕ) {q : ℤ} (hq : q = q₀) (p' : ℤ)
    (v : (elemStep (K := K) s₀ q₀ a₀ k).EvalOneGroup (s₀ + 1) q) :
    v ∈ (elemStep (K := K) s₀ q₀ a₀ k).spectralCycles r' (s₀ + 1) q p' ↔
      v = 0 ∨ a₀ - 2 * (k : ℤ) ≤ p' := by
  let E := elemStep (K := K) s₀ q₀ a₀ k
  have hE_next : IsEmpty (E.BidegIdx (s₀ + 1 + 1) q) := ⟨fun ⟨b, hb⟩ => by
    cases b <;> simp only [E, elemStep, Bool.cond_true, Bool.cond_false] at hb <;> omega⟩
  constructor
  · rintro ⟨h1, -⟩
    refine or_iff_not_imp_left.mpr fun hv => ?_
    -- A nonzero cochain is nonzero on the target generator.
    have hne : v ⟨true, rfl, hq.symm⟩ ≠ 0 := by
      intro h0; apply hv; funext ⟨b, hb⟩
      cases b with
      | true => exact h0
      | false => simp only [elemStep, Bool.cond_false] at hb; omega
    exact h1 ⟨true, rfl, hq.symm⟩ hne
  · rintro (rfl | ha)
    · exact Submodule.zero_mem _
    · refine ⟨fun ⟨b, hb⟩ _ => ?_, fun x _ => hE_next.elim x⟩
      cases b with
      | true => exact ha
      | false => simp only [elemStep, Bool.cond_false] at hb; omega

/-- For the summand `0 → K[β] --(β^k)--> K[β] → 0`, a nonzero cochain in the homological degree
`s₀ + 1` of the target generator lies in `B_{r + 1}^p` exactly when `a₀ ≤ p + r` and
`a₀ - 2 k ≤ p`. -/
private lemma elemStep_mem_boundaries_succ (s₀ q₀ a₀ : ℤ) (k r : ℕ) {q : ℤ} (hq : q = q₀) (p' : ℤ)
    (v : (elemStep (K := K) s₀ q₀ a₀ k).EvalOneGroup (s₀ + 1) q) :
    v ∈ (elemStep (K := K) s₀ q₀ a₀ k).spectralBoundaries (r + 1) (s₀ + 1) q p' ↔
      v = 0 ∨ (a₀ ≤ p' + (r : ℤ) ∧ a₀ - 2 * (k : ℤ) ≤ p') := by
  let E := elemStep (K := K) s₀ q₀ a₀ k
  have hF : E.hDeg false = s₀ + 1 - 1 ∧ E.qDeg false = q :=
    ⟨(add_sub_cancel_right s₀ 1).symm, hq.symm⟩
  have hT : E.hDeg true = s₀ + 1 - 1 + 1 ∧ E.qDeg true = q :=
    ⟨(sub_add_cancel (s₀ + 1) 1).symm, hq.symm⟩
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    refine or_iff_not_imp_left.mpr fun hdu => ?_
    -- The cochain `u` is nonzero on the source generator, and so is `d u` on the target
    -- generator.
    have hne : u ⟨false, hF⟩ ≠ 0 := by
      intro h0; apply hdu
      have hu : u = 0 := by
        funext ⟨b, hb⟩
        cases b with
        | false => exact h0
        | true => simp only [elemStep, Bool.cond_true] at hb; omega
      rw [hu, map_zero]
    have hne2 : E.evalOneD (s₀ + 1 - 1) q u ⟨true, hT⟩ ≠ 0 := fun h0 =>
      hne ((elemStep_evalOneLin_apply s₀ q₀ a₀ k u hT hF).symm.trans h0)
    have ha1 : a₀ ≤ p' + (r : ℤ) := hu1 ⟨false, hF⟩ hne
    have ha2 : a₀ - 2 * (k : ℤ) ≤ p' + (r : ℤ) - (r : ℤ) := hu2 ⟨true, hT⟩ hne2
    exact ⟨ha1, by omega⟩
  · rintro (rfl | ⟨ha1, ha2⟩)
    · exact Submodule.zero_mem _
    · -- `v` is the differential of the cochain with the same value on the source generator.
      let u : E.EvalOneGroup (s₀ + 1 - 1) q := fun _ => v ⟨true, rfl, hq.symm⟩
      refine ⟨u, ⟨fun ⟨b, hb⟩ _ => ?_, fun ⟨b, hb⟩ _ => ?_⟩, ?_⟩
      · cases b with
        | false => exact ha1
        | true => simp only [elemStep, Bool.cond_true] at hb; omega
      · cases b with
        | false => simp only [elemStep, Bool.cond_false] at hb; omega
        | true =>
          -- The target generator has annular degree `a₀ - 2 k`.
          change a₀ - 2 * (k : ℤ) ≤ p' + (r : ℤ) - (r : ℤ)
          omega
      · funext ⟨b, hb⟩
        cases b with
        | false => simp only [elemStep, Bool.cond_false] at hb; omega
        | true => exact elemStep_evalOneLin_apply s₀ q₀ a₀ k u hb hF

/-- The class of the target generator of `0 → K[β] --(β^k)--> K[β] → 0` is nonzero on `E_{r + 1}`
exactly in filtration degree `a₀ - 2 k` and for `r + 1 ≤ 2 k`. -/
private lemma finrank_spectralPage_elemStep_succ (s₀ q₀ a₀ : ℤ) (k r : ℕ) {q : ℤ} (hq : q = q₀)
    (p : ℤ) :
    Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).SpectralPage (r + 1) (s₀ + 1) q p) =
      if r + 1 ≤ 2 * k then (if p = a₀ - 2 * (k : ℤ) then 1 else 0) else 0 := by
  have : Unique ((elemStep (K := K) s₀ q₀ a₀ k).BidegIdx (s₀ + 1) q) :=
    ⟨⟨⟨true, rfl, hq.symm⟩⟩, fun ⟨b, hb⟩ => by
      cases b with
      | true => rfl
      | false => simp only [elemStep, Bool.cond_false] at hb; omega⟩
  rw [finrank_spectralPage_of_dichotomy _ r (s₀ + 1) q p
    (elemStep_mem_cycles_succ s₀ q₀ a₀ k (r + 1) hq p)
    (elemStep_mem_cycles_succ s₀ q₀ a₀ k r hq (p - 1))
    (elemStep_mem_boundaries_succ s₀ q₀ a₀ k r hq p), Fintype.card_unique]
  split_ifs <;> omega

/-- On `elemStep s₀ q₀ a₀ k` (`k > 0`), page `E_{r + 1}` survives iff `r + 1 ≤ 2 k`
(equivalently `2 k > r`, i.e., `k > r / 2`), with dimension `1` at `(s₀, q₀, a₀)` and
`(s₀ + 1, q₀, a₀ - 2 k)`. -/
theorem finrank_spectralPage_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (r : ℕ) (s q p : ℤ) :
    Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).SpectralPage (r + 1) s q p) =
      if r + 1 ≤ 2 * k then
        (if s = s₀ ∧ q = q₀ ∧ p = a₀ then 1 else 0) +
        (if s = s₀ + 1 ∧ q = q₀ ∧ p = a₀ - 2 * (k : ℤ) then 1 else 0)
      else 0 := by
  by_cases hq : q = q₀
  swap
  · -- No generator has quantum degree `q`.
    rw [finrank_spectralPage_eq_zero_of_isEmpty _ (r + 1) s q p
      ⟨fun ⟨_, hb⟩ => hq hb.right.symm⟩]
    split_ifs <;> omega
  rcases eq_or_ne s₀ s with rfl | hs
  · -- Homological degree of the source generator.
    rw [finrank_spectralPage_elemStep_base s₀ q₀ a₀ k r hq p]
    split_ifs <;> omega
  rcases eq_or_ne (s₀ + 1) s with rfl | hs1
  · -- Homological degree of the target generator.
    rw [finrank_spectralPage_elemStep_succ s₀ q₀ a₀ k r hq p]
    split_ifs <;> omega
  · -- No generator has homological degree `s`.
    rw [finrank_spectralPage_eq_zero_of_isEmpty _ (r + 1) s q p ⟨fun ⟨b, hb⟩ => by
      cases b with
      | false => exact hs hb.left
      | true => exact hs1 hb.left⟩]
    split_ifs <;> omega

/-! ### The page formula -/

/-- The pages of the empty normal form vanish. -/
private lemma finrank_spectralPage_normalForm_nil (r : ℕ) (s q p : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) []).SpectralPage (r + 1) s q p) = 0 := by
  rw [LinearEquiv.finrank_eq (normalFormComplexNilIso.toHomotopyEquiv.spectralPageEquiv r s q p),
    finrank_spectralPage_zeroComplex]

/-- The pages of a normal form are the sums of the contributions of its summands. -/
private lemma finrank_spectralPage_normalForm_cons (x : ElemSummand) (L : List ElemSummand)
    (r : ℕ) (s q p : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) (x :: L)).SpectralPage (r + 1) s q p) =
      Module.finrank K ((x.toComplex (K := K)).SpectralPage (r + 1) s q p) +
        Module.finrank K ((normalFormComplex (K := K) L).SpectralPage (r + 1) s q p) := by
  rw [LinearEquiv.finrank_eq
      ((normalFormComplexConsIso x L).toHomotopyEquiv.spectralPageEquiv r s q p),
    LinearEquiv.finrank_eq (spectralPageDirectSumEquiv _ _ r s q p), Module.finrank_prod]

/-- The page `E_{r + 1}` of a reduced normal form `L` in terms of the multiplicities of its
summands, where `M` is any bound for the exponents `k` of the summands
`0 → K[β] --(β^k)--> K[β] → 0` of `L`. -/
private lemma finrank_spectralPage_normalForm (L : List ElemSummand) (M r : ℕ)
    (hL : IsReducedNormalForm L) (hM : maxStepDeg L ≤ M) (s q p : ℤ) :
    Module.finrank K ((normalFormComplex (K := K) L).SpectralPage (r + 1) s q p) =
      normalFormZeroCount L s q p +
        ∑ i ∈ (Finset.Icc 1 M).filter (fun k => r + 1 ≤ 2 * k),
          (normalFormStepCount L i s q p +
            normalFormStepCount L i (s - 1) q (p + 2 * (i : ℤ))) := by
  induction L with
  | nil =>
    rw [finrank_spectralPage_normalForm_nil]
    simp [normalFormZeroCount, normalFormStepCount]
  | cons x L ih =>
    have hL' : IsReducedNormalForm L := fun y hy => hL y (List.mem_cons_of_mem x hy)
    rw [finrank_spectralPage_normalForm_cons]
    cases x with
    | zero s₀ q₀ a₀ =>
      rw [ih hL' hM]
      -- The head summand is `elemZero s₀ q₀ a₀`.
      change Module.finrank K ((elemZero (K := K) s₀ q₀ a₀).SpectralPage (r + 1) s q p) + _ = _
      rw [finrank_spectralPage_elemZero, normalFormZeroCount_cons_zero]
      simp only [normalFormStepCount_cons_zero]
      omega
    | step s₀ q₀ a₀ k =>
      have hk : 0 < k := hL (.step s₀ q₀ a₀ k) List.mem_cons_self
      have hkM : k ≤ M := (le_max_left k (maxStepDeg L)).trans hM
      have hM' : maxStepDeg L ≤ M := (le_max_right k (maxStepDeg L)).trans hM
      rw [ih hL' hM']
      -- The head summand is `elemStep s₀ q₀ a₀ k`.
      change Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).SpectralPage (r + 1) s q p) + _ = _
      rw [finrank_spectralPage_elemStep s₀ q₀ a₀ k, normalFormZeroCount_cons_step,
        sum_normalFormStepCount_cons_step]
      -- The index `k` occurs in the sum exactly when `r + 1 ≤ 2 k`.
      simp only [Finset.mem_filter, Finset.mem_Icc.mpr ⟨hk, hkM⟩, true_and]
      omega

/-- **The pages of the spectral sequence** (end of Section 1): the up-to-homotopy representative
determines every page of the spectral sequence from sutured annular Khovanov homology to Khovanov
homology. For `j ≥ 1`,
`E_j ≅ W_0 ⊕ ⨁_{k ≥ j/2} (K ⊕ t z^{-2k} K) ⊗ W_k`.

In tridegree `(s, q, p)`, with `j = r + 1`:
`dim E_j^{s, q, p} = dim W_0^{s, q, p} + ∑_{2k ≥ j} (dim W_k^{s, q, p} +
dim W_k^{s - 1, q, p + 2k})`.

The paper prints the range of summation as `k > j/2`. A summand
`0 → K[β] --(β^k)--> K[β] → 0` survives up to and including the page `E_{2k}`, as the paper's own
explanation says, so the range is `k ≥ j/2`. -/
theorem finrank_spectralPage_eq_dimW (C : GradedFreePolyComplex K) (r : ℕ) (s q p : ℤ) :
    Module.finrank K (C.SpectralPage (r + 1) s q p) =
      C.dimW 0 s q p +
        ∑ i ∈ (Finset.Icc 1 C.maxTorsionOrder).filter (fun k => r + 1 ≤ 2 * k),
          (C.dimW i s q p + C.dimW i (s - 1) q (p + 2 * (i : ℤ))) := by
  obtain ⟨e⟩ := C.homotopyEquiv_chosenReducedNormalForm
  rw [LinearEquiv.finrank_eq (e.spectralPageEquiv r s q p),
    finrank_spectralPage_normalForm C.chosenReducedNormalForm
      (maxStepDeg C.chosenReducedNormalForm) r C.isReducedNormalForm_chosen le_rfl s q p]
  -- For `i ≥ 1`, `C.dimW i` is the multiplicity `normalFormStepCount` by definition.
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  obtain ⟨k, rfl⟩ :=
    Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).left).left
  rfl

end SpectralSequence

end Papers.arxiv_1505_04484.GradedFreePolyComplex
