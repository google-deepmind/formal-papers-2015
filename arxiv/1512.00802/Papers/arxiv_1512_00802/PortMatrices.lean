module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, "The steady states of
   coupled dynamical systems compose according to matrix arithmetic", arXiv:1512.00802 (v2),
   https://arxiv.org/abs/1512.00802. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Papers.arxiv_1512_00802.SetMatrices
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Port Matrices over Complete Commutative Semirings and Discrete Steady States

Formalizes matrices over complete commutative semirings, the symmetric monoidal matrix wiring
functor `Mat`, the cardinality transformation `# : MatS ⟶ Mat`, and the compositional steady-state
matrix transformation `Stst : DS ⟶ Mat` from Sections 2.5–2.6 and 4.1–4.4 of David I. Spivak,
*The steady states of coupled dynamical systems compose according to matrix arithmetic*
(`arXiv:1512.00802v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1512_00802.CompleteCommSemiring`, `instCompleteCommSemiringENat`,
  `instCompleteCommSemiringENNReal`, `enat_card_sigma`
- `Papers.arxiv_1512_00802.PortMatrix`, `PortMatrix.unit`, `PortMatrix.par`, `PortMatrix.wire`,
  `PortMatrix.partialTrace`, `PortMatrix.par_eq_kronecker`,
  `PortMatrix.partialTrace_eq_partialTraceLeft`, `PortMatrix.serial_works`,
  `PortMatrix.trace_works`
- `Papers.arxiv_1512_00802.MatFunctor`, `instLaxMonoidalMatFunctor`, `instLaxBraidedMatFunctor`
- `Papers.arxiv_1512_00802.cardMatS`, `instIsMonoidalCardMatS`,
  `Papers.arxiv_1512_00802.DiscreteSystem.steadyStatePortMatrix`, `ststDS`,
  `ststSetDS_comp_cardMatS`, `instIsMonoidalStstDS`

## Source correspondence

- Section 2.5 (`DS--Invariant.tex:877-910`): `CompleteCommSemiring`, `ENat`/`ENNReal`
  instances, infinity arithmetic.
- Definition 2.22 (`888-892`), Eq. (8) (`1113-1116`), Definition 4.5 (`1743-1748`),
  Definition 4.10 (`1813-1820`), Definition 4.21 (`1969-1977`),
  Example 4.22 (`1979-2032`), Example 4.23 (`2034-2063`),
  Theorem 4.24 (`2067-2118`): `PortMatrix`, `partialTrace`, `serial_works`,
  `trace_works`, `MatFunctor`.
- Definition 2.28 (`1122-1130`), Definition 4.28
  (`2192-2200`), Theorem 4.29 (`2202-2242`),
  Theorem 4.40 (`2360-2378`): `ststDS`, `cardMatS`,
  `ststSetDS_comp_cardMatS`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory

universe r w

/-! ### 1. Complete Commutative Semirings (Section 2.5) -/

/-- A complete commutative semiring (Section 2.5, `DS--Invariant.tex:881-892`): a commutative
semiring `R : Type r` equipped with an infinitary summation `sSum` over arbitrary index types
`ι : Type w` satisfying empty, singleton, reindexing, partition (sigma), distributivity, and
finite-sum laws. -/
class CompleteCommSemiring (R : Type r) extends CommSemiring R where
  /-- Infinitary sum over an index type `ι : Type w`. -/
  sSum : ∀ {ι : Type w}, (ι → R) → R
  /-- The sum over an empty index type is `0`. -/
  sSum_empty : ∀ {ι : Type w} [IsEmpty ι] (f : ι → R), sSum f = 0
  /-- The sum over a singleton index type is its unique value. -/
  sSum_unique : ∀ {ι : Type w} [Unique ι] (f : ι → R), sSum f = f default
  /-- Reindexing along an equivalence leaves `sSum` unchanged. -/
  sSum_equiv : ∀ {ι κ : Type w} (e : ι ≃ κ) (f : κ → R), sSum (f ∘ e) = sSum f
  /-- Associativity (partition law) of infinitary sums over a sigma type. -/
  sSum_sigma : ∀ {α : Type w} {β : α → Type w} (f : (Σ a, β a) → R),
    sSum (fun a ↦ sSum (fun b ↦ f ⟨a, b⟩)) = sSum f
  /-- Left distributivity of multiplication over infinitary sums. -/
  sSum_mul_left : ∀ {ι : Type w} (c : R) (f : ι → R),
    c * sSum f = sSum (fun i ↦ c * f i)
  /-- Right distributivity of multiplication over infinitary sums. -/
  sSum_mul_right : ∀ {ι : Type w} (f : ι → R) (c : R),
    sSum f * c = sSum (fun i ↦ f i * c)
  /-- Agreement with `Finset.sum` on finite index types. -/
  sSum_eq_finset_sum : ∀ {ι : Type w} [Fintype ι] (f : ι → R),
    sSum f = ∑ i : ι, f i

namespace CompleteCommSemiring

variable {R : Type r} [CompleteCommSemiring.{r, w} R]

/-- Congruence for `sSum`. -/
lemma sSum_congr {ι : Type w} {f g : ι → R} (h : ∀ i, f i = g i) : sSum f = sSum g :=
  congrArg sSum (funext h)

/-- Product-of-sums / Fubini law for `sSum`. -/
lemma sSum_prod {α β : Type w} (f : α × β → R) :
    sSum (fun a ↦ sSum (fun b ↦ f (a, b))) = sSum f :=
  (sSum_sigma (R := R) (fun p : Σ _ : α, β ↦ f (p.1, p.2))).trans
    (sSum_equiv (R := R) (Equiv.sigmaEquivProd α β) f)

/-- Distributivity of a product of two infinitary sums into a sum over the product index type. -/
lemma sSum_mul_sSum {α β : Type w} (f : α → R) (g : β → R) :
    sSum f * sSum g = sSum (fun p : α × β ↦ f p.1 * g p.2) := by
  rw [sSum_mul_right]
  exact (sSum_congr fun a ↦ sSum_mul_left (f a) g).trans (sSum_prod (fun p ↦ f p.1 * g p.2))

/-- Summing over the fiber `{k : ι // e k = j}` of a bijection `e : ι ≃ κ` picks out `e.symm j`. -/
lemma sSum_fiber_equiv {ι κ : Type w} (e : ι ≃ κ) (j : κ) (f : ι → R) :
    sSum (fun k : {k : ι // e k = j} ↦ f k.1) = f (e.symm j) := by
  let _ : Unique {k : ι // e k = j} :=
    { default := ⟨e.symm j, e.apply_symm_apply j⟩
      uniq := fun ⟨k, hk⟩ ↦ Subtype.ext (e.injective (hk.trans (e.apply_symm_apply j).symm)) }
  exact sSum_unique (fun k : {k : ι // e k = j} ↦ f k.1)

end CompleteCommSemiring

/-- `ENNReal` (`ℝ≥0∞`) is a complete commutative semiring via `tsum` (Section 2.5). -/
noncomputable instance instCompleteCommSemiringENNReal :
    CompleteCommSemiring.{0, w} ENNReal where
  sSum f := ∑' i, f i
  sSum_empty _ := tsum_empty
  sSum_unique f := by rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  sSum_equiv e f := Equiv.tsum_eq e f
  sSum_sigma f := (tsum_sigma' f).symm
  sSum_mul_left _ _ := ENNReal.tsum_mul_left.symm
  sSum_mul_right _ _ := ENNReal.tsum_mul_right.symm
  sSum_eq_finset_sum f := tsum_fintype f

@[simp]
lemma CompleteCommSemiring.sSum_ennreal {ι : Type w} (f : ι → ENNReal) :
    CompleteCommSemiring.sSum f = ∑' i, f i := by rfl

private lemma enat_toENNReal_iSup {α : Type*} (g : α → ENat) :
    (⨆ a, g a).toENNReal = ⨆ a, (g a).toENNReal := by
  apply le_antisymm
  · cases hS : (⨆ a, g a) with
    | top =>
      rw [ENat.toENNReal_top, ← ENNReal.iSup_natCast]
      refine iSup_le fun n ↦ ?_
      by_contra hlt
      have hbound : ∀ a, g a ≤ n := fun a ↦
        le_of_lt (ENat.toENNReal_lt.mp (by
          simpa using lt_of_le_of_lt (le_iSup (fun b ↦ (g b).toENNReal) a) (not_le.mp hlt)))
      exact absurd (hS ▸ iSup_le hbound : (⊤ : ENat) ≤ n) (by simp)
    | coe n =>
      cases n with
      | zero => simp
      | succ m =>
        have hex : ∃ a, (m.succ : ENat) ≤ g a := by
          by_contra hno
          push Not at hno
          have hle : ∀ a, g a ≤ m := fun a ↦ by
            cases ha : g a with
            | top => exact absurd (ha ▸ hno a) (by simp)
            | coe k =>
              have h := hno a; rw [ha] at h
              exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp h))
          exact absurd (Nat.cast_le.mp (hS ▸ iSup_le hle)) (Nat.not_succ_le_self m)
        rcases hex with ⟨a, ha⟩
        exact (ENat.toENNReal_mono ha).trans (le_iSup (fun b ↦ (g b).toENNReal) a)
  · exact iSup_le fun a ↦ ENat.toENNReal_mono (le_iSup g a)

private lemma enat_toENNReal_iSup_sum {ι : Type w} (f : ι → ENat) :
    (⨆ s : Finset ι, ∑ i ∈ s, f i).toENNReal = ∑' i, (f i).toENNReal := by
  rw [enat_toENNReal_iSup, tsum_eq_iSup_sum]
  congr 1; funext s
  exact map_sum ENat.toENNRealRingHom f s

/-- `ENat` (`ℕ∞`) is a complete commutative semiring via supremum of finite partial sums
(Section 2.5). -/
noncomputable instance instCompleteCommSemiringENat :
    CompleteCommSemiring.{0, w} ENat where
  sSum f := ⨆ s : Finset _, ∑ i ∈ s, f i
  sSum_empty _ := by
    apply ENat.toENNReal_inj.mp
    rw [enat_toENNReal_iSup_sum, ENat.toENNReal_zero]
    exact tsum_empty
  sSum_unique f := by
    apply ENat.toENNReal_inj.mp
    rw [enat_toENNReal_iSup_sum, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  sSum_equiv e f := by
    apply ENat.toENNReal_inj.mp
    rw [enat_toENNReal_iSup_sum, enat_toENNReal_iSup_sum]
    exact Equiv.tsum_eq e (fun k ↦ (f k).toENNReal)
  sSum_sigma f := by
    apply ENat.toENNReal_inj.mp
    rw [enat_toENNReal_iSup_sum, enat_toENNReal_iSup_sum]
    simp_rw [enat_toENNReal_iSup_sum]
    exact (tsum_sigma' (fun p ↦ (f p).toENNReal)).symm
  sSum_mul_left c f := by
    apply ENat.toENNReal_inj.mp
    rw [ENat.toENNReal_mul, enat_toENNReal_iSup_sum, enat_toENNReal_iSup_sum]
    simp_rw [ENat.toENNReal_mul]
    exact ENNReal.tsum_mul_left.symm
  sSum_mul_right f c := by
    apply ENat.toENNReal_inj.mp
    rw [ENat.toENNReal_mul, enat_toENNReal_iSup_sum, enat_toENNReal_iSup_sum]
    simp_rw [ENat.toENNReal_mul]
    exact ENNReal.tsum_mul_right.symm
  sSum_eq_finset_sum f := by
    apply ENat.toENNReal_inj.mp
    rw [enat_toENNReal_iSup_sum]
    change ∑' i, (f i).toENNReal = ENat.toENNRealRingHom (∑ i, f i)
    rw [map_sum]
    exact tsum_fintype (fun i ↦ (f i).toENNReal)

@[simp]
lemma CompleteCommSemiring.sSum_enat {ι : Type w} (f : ι → ENat) :
    CompleteCommSemiring.sSum f = ⨆ s : Finset ι, ∑ i ∈ s, f i := by rfl

lemma enat_toENNReal_sSum {ι : Type w} (f : ι → ENat) :
    (CompleteCommSemiring.sSum f).toENNReal = ∑' i, (f i).toENNReal :=
  enat_toENNReal_iSup_sum f

/-! #### Infinity-arithmetic remarks (`DS--Invariant.tex:886`) -/

private lemma enat_add_top (r : ENat) : r + ⊤ = ⊤ := add_top r

private lemma enat_zero_mul_top : (0 : ENat) * ⊤ = 0 := zero_mul ⊤

private lemma enat_mul_top {r : ENat} (hr : r ≠ 0) : r * ⊤ = ⊤ := WithTop.mul_top hr

private lemma ennreal_add_top (r : ENNReal) : r + ⊤ = ⊤ := add_top r

private lemma ennreal_zero_mul_top : (0 : ENNReal) * ⊤ = 0 := zero_mul ⊤

private lemma ennreal_mul_top {r : ENNReal} (hr : r ≠ 0) : r * ⊤ = ⊤ := ENNReal.mul_top hr

/-! #### Cardinality of sigma types in `ENat` -/

private lemma enat_card_sigma_finset {ι : Type w} (β : ι → Type w) (s : Finset ι) :
    ENat.card (Σ i : s, β i.1) = ∑ i ∈ s, ENat.card (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : IsEmpty (Σ i : (∅ : Finset ι), β i.1) := ⟨fun ⟨⟨_, hi⟩, _⟩ ↦ by simp at hi⟩
    have : Fintype (Σ i : (∅ : Finset ι), β i.1) := Fintype.ofIsEmpty
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    let e : (Σ i : ↥(insert a s), β i.1) ≃ β a ⊕ (Σ i : s, β i.1) :=
      { toFun := fun ⟨⟨i, hi⟩, b⟩ ↦
          if hia : i = a then Sum.inl (hia ▸ b)
          else Sum.inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩, b⟩
        invFun := fun
          | Sum.inl b => ⟨⟨a, Finset.mem_insert_self a s⟩, b⟩
          | Sum.inr ⟨⟨i, hi⟩, b⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, b⟩
        left_inv := by
          rintro ⟨⟨i, hi⟩, b⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        right_inv := by
          rintro (b | ⟨⟨i, hi⟩, b⟩)
          · simp
          · have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
            simp [hia] }
    rw [ENat.card_congr e, ENat.card_sum]

/-- Cardinality of a dependent sum `Σ i, β i` equals the `ENat` complete-semiring sum of the fiber
cardinalities. -/
theorem enat_card_sigma {ι : Type w} (β : ι → Type w) :
    ENat.card (Σ i, β i) = CompleteCommSemiring.sSum (fun i ↦ ENat.card (β i)) := by
  classical
  rw [CompleteCommSemiring.sSum_enat]
  apply le_antisymm
  · by_cases hfin : Finite (Σ i, β i)
    · have : Finite {i : ι // Nonempty (β i)} :=
        Finite.of_injective (fun i : {i : ι // Nonempty (β i)} ↦
          (⟨i.1, Classical.choice i.2⟩ : Σ i, β i))
          (fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h))
      have := Fintype.ofFinite {i : ι // Nonempty (β i)}
      let s : Finset ι := (Finset.univ : Finset {i : ι // Nonempty (β i)}).image Subtype.val
      let e : (Σ i, β i) ≃ (Σ i : s, β i.1) :=
        { toFun := fun ⟨i, b⟩ ↦
            ⟨⟨i, Finset.mem_image.mpr ⟨⟨i, ⟨b⟩⟩, Finset.mem_univ _, rfl⟩⟩, b⟩
          invFun := fun ⟨⟨i, _⟩, b⟩ ↦ ⟨i, b⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [ENat.card_congr e, enat_card_sigma_finset]
      exact le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, ENat.card (β i)) s
    · have : Infinite (Σ i, β i) := not_finite_iff_infinite.mp hfin
      rw [ENat.card_eq_top_of_infinite]
      by_cases hex : ∃ i : ι, Infinite (β i)
      · rcases hex with ⟨i, hi⟩
        have htop : (⊤ : ENat) = ∑ j ∈ ({i} : Finset ι), ENat.card (β j) := by
          simp [ENat.card_eq_top_of_infinite]
        rw [htop]
        exact le_iSup (fun t : Finset ι ↦ ∑ j ∈ t, ENat.card (β j)) {i}
      · push Not at hex
        have hinf : Infinite {i : ι // Nonempty (β i)} := by
          by_contra hfinS
          have : Finite {i : ι // Nonempty (β i)} := not_infinite_iff_finite.mp hfinS
          let e : (Σ i, β i) ≃ (Σ i : {i : ι // Nonempty (β i)}, β i.1) :=
            { toFun := fun ⟨i, b⟩ ↦ ⟨⟨i, ⟨b⟩⟩, b⟩
              invFun := fun ⟨⟨i, _⟩, b⟩ ↦ ⟨i, b⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have : Finite (Σ i : {i : ι // Nonempty (β i)}, β i.1) :=
            @Finite.instSigma _ _ _ (fun i ↦ hex i.1)
          exact hfin (Finite.of_equiv _ e.symm)
        have htop : (⨆ s : Finset ι, (∑ i ∈ s, ENat.card (β i)).toENNReal) = ⊤ := by
          rw [← top_le_iff, ← ENNReal.iSup_natCast]
          refine iSup_le fun n ↦ ?_
          let f := Infinite.natEmbedding {i : ι // Nonempty (β i)}
          let t : Finset ι := (Finset.range n).image (fun k ↦ (f k).1)
          have hcard : t.card = n := by
            rw [Finset.card_image_of_injective _ (fun a b hab ↦ f.injective (Subtype.ext hab)),
              Finset.card_range]
          have hge : ∀ i ∈ t, (1 : ENat) ≤ ENat.card (β i) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
            have h1 : ENat.card PUnit.{w + 1} ≤ ENat.card (β (f k).1) :=
              ENat.card_le_card_of_injective (f := fun _ : PUnit.{w + 1} ↦ Classical.choice (f k).2)
                (fun _ _ _ ↦ rfl)
            simpa using h1
          have hsum : (n : ENat) ≤ ∑ i ∈ t, ENat.card (β i) :=
            (show (n : ENat) = ∑ _i ∈ t, (1 : ENat) by simp [hcard]).trans_le
              (Finset.sum_le_sum hge)
          have hsum' : (n : ENNReal) ≤ (∑ i ∈ t, ENat.card (β i)).toENNReal := by
            simpa using ENat.toENNReal_mono hsum
          exact hsum'.trans (le_iSup (fun s : Finset ι ↦ (∑ i ∈ s, ENat.card (β i)).toENNReal) t)
        rw [top_le_iff]
        apply ENat.toENNReal_inj.mp
        rw [ENat.toENNReal_top, enat_toENNReal_iSup, htop]
  · refine iSup_le fun s ↦ ?_
    rw [← enat_card_sigma_finset]
    exact ENat.card_le_card_of_injective
      (f := fun p : Σ i : s, β i.1 ↦ (⟨p.1.1, p.2⟩ : Σ i, β i))
      (fun ⟨⟨i₁, h₁⟩, b₁⟩ ⟨⟨i₂, h₂⟩, b₂⟩ h ↦ by cases h; rfl)

/-! ### 2. Port Matrices, Parallel Composition, Wiring, and Partial Trace -/

/-- An `(X.inVal, X.outVal)`-matrix with entries in `R`
(Definitions 2.22, 4.5). -/
abbrev PortMatrix (R : Type r) (X : Box (Type w)) : Type (max w r) :=
  X.inVal × X.outVal → R

namespace PortMatrix

/-- The unit port matrix on the closed box `□`, with unique entry `1`
(Definition 4.10). -/
def unit {R : Type r} [One R] : PortMatrix R (Box.closed (Type w)) := fun _ ↦ 1

/-- Parallel composition (Kronecker product) `M₁ ⊗ M₂` of port matrices
(Definition 4.10, Eq. (17)). -/
def par {R : Type r} [Mul R] {X₁ X₂ : Box (Type w)}
    (M₁ : PortMatrix R X₁) (M₂ : PortMatrix R X₂) : PortMatrix R (X₁.par X₂) :=
  fun p ↦
    M₁ ((X₁.parInEquiv X₂ p.1).1, (X₁.parOutEquiv X₂ p.2).1) *
      M₂ ((X₁.parInEquiv X₂ p.1).2, (X₁.parOutEquiv X₂ p.2).2)

/-- Wiring application `Mat(φ)(M)` of a wiring diagram `φ : X ⟶ Y` to a port matrix `M`
(Definition 4.21, Eq. (23)). -/
def wire {R : Type r} [CompleteCommSemiring.{r, w} R] {X Y : Box (Type w)}
    (φ : X ⟶ Y) (M : PortMatrix R X) : PortMatrix R Y :=
  fun p ↦
    CompleteCommSemiring.sSum
      (fun k : {k : X.outVal // voutp φ k = p.2} ↦ M (vinp φ (p.1, k.1), k.1))

/-- Convert a port matrix on `X` to a Mathlib `Matrix X.inVal X.outVal R`. -/
def toMatrix {R : Type r} {X : Box (Type w)} (M : PortMatrix R X) :
    Matrix X.inVal X.outVal R := fun i j ↦ M (i, j)

/-- Construct a port matrix on a single-port box `Box.ofSingle A B` from `M : A × B → R`. -/
def ofSingle {R : Type r} {A B : Type w} (M : A × B → R) : PortMatrix R (Box.ofSingle A B) :=
  fun p ↦ M (typeProdSingleEquiv A p.1, typeProdSingleEquiv B p.2)

@[simp]
lemma unit_apply {R : Type r} [One R]
    (i : (Box.closed (Type w)).inVal) (j : (Box.closed (Type w)).outVal) :
    (unit.{r, w} : PortMatrix R (Box.closed (Type w))) (i, j) = 1 := by rfl

@[simp]
lemma par_apply {R : Type r} [Mul R] {X₁ X₂ : Box (Type w)}
    (M₁ : PortMatrix R X₁) (M₂ : PortMatrix R X₂)
    (i : (X₁.par X₂).inVal) (j : (X₁.par X₂).outVal) :
    (M₁.par M₂) (i, j) =
      M₁ ((X₁.parInEquiv X₂ i).1, (X₁.parOutEquiv X₂ j).1) *
        M₂ ((X₁.parInEquiv X₂ i).2, (X₁.parOutEquiv X₂ j).2) := by rfl

@[simp]
lemma wire_apply {R : Type r} [CompleteCommSemiring.{r, w} R] {X Y : Box (Type w)}
    (φ : X ⟶ Y) (M : PortMatrix R X) (i : Y.inVal) (j : Y.outVal) :
    (M.wire φ) (i, j) =
      CompleteCommSemiring.sSum
        (fun k : {k : X.outVal // voutp φ k = j} ↦ M (vinp φ (i, k.1), k.1)) := by rfl

@[simp]
lemma toMatrix_apply {R : Type r} {X : Box (Type w)} (M : PortMatrix R X)
    (i : X.inVal) (j : X.outVal) : M.toMatrix i j = M (i, j) := by rfl

@[simp]
lemma ofSingle_apply {R : Type r} {A B : Type w} (M : A × B → R)
    (i : (Box.ofSingle A B).inVal) (j : (Box.ofSingle A B).outVal) :
    ofSingle M (i, j) = M (typeProdSingleEquiv A i, typeProdSingleEquiv B j) := by rfl

/-- Agreement of parallel composition `PortMatrix.par` with Mathlib's Kronecker product
`Matrix.kroneckerMap (· * ·)` (Definition 4.10,
Eq. (17)). -/
theorem par_eq_kronecker {R : Type r} [Mul R] {X₁ X₂ : Box (Type w)}
    (M₁ : PortMatrix R X₁) (M₂ : PortMatrix R X₂)
    (i : (X₁.par X₂).inVal) (j : (X₁.par X₂).outVal) :
    (M₁.par M₂) (i, j) =
      Matrix.kroneckerMap (· * ·) M₁.toMatrix M₂.toMatrix
        (X₁.parInEquiv X₂ i) (X₁.parOutEquiv X₂ j) := by rfl

/-- Matrix-level agreement of `PortMatrix.par` with `Matrix.kroneckerMap (· * ·)` up to the
canonical port-product reindexing. -/
theorem toMatrix_par {R : Type r} [Mul R] {X₁ X₂ : Box (Type w)}
    (M₁ : PortMatrix R X₁) (M₂ : PortMatrix R X₂) :
    (M₁.par M₂).toMatrix =
      Matrix.reindex (X₁.parInEquiv X₂).symm (X₁.parOutEquiv X₂).symm
        (Matrix.kroneckerMap (· * ·) M₁.toMatrix M₂.toMatrix) := by
  ext i j
  rw [toMatrix_apply, par_eq_kronecker, Matrix.reindex_apply]
  rfl

/-- Collapse `(M.wire φ) (i, j)` when `voutp φ` is given by a bijection `eOut` and `vinp φ`
depends only on the outer input. -/
lemma wire_of_bijection {R : Type r} [CompleteCommSemiring.{r, w} R] {X Y : Box (Type w)}
    (φ : X ⟶ Y) (M : PortMatrix R X)
    (fIn : Y.inVal → X.inVal) (eOut : X.outVal ≃ Y.outVal)
    (hIn : ∀ i k, vinp φ (i, k) = fIn i) (hOut : ∀ k, voutp φ k = eOut k)
    (i : Y.inVal) (j : Y.outVal) :
    (M.wire φ) (i, j) = M (fIn i, eOut.symm j) := by
  rw [wire_apply]
  have heq : (fun k : {k : X.outVal // voutp φ k = j} ↦ M (vinp φ (i, k.1), k.1)) =
      (fun k : {k : X.outVal // eOut k = j} ↦ M (fIn i, k.1)) ∘
        (Equiv.subtypeEquivRight fun k ↦ by rw [hOut k]) := by
    funext ⟨k, hk⟩; simp [hIn]
  rw [heq, CompleteCommSemiring.sSum_equiv]
  exact CompleteCommSemiring.sSum_fiber_equiv eOut j (fun k ↦ M (fIn i, k))

/-- Identity law for matrix wiring: `M.wire (𝟙 X) = M`. -/
@[simp]
theorem wire_id {R : Type r} [CompleteCommSemiring.{r, w} R] {X : Box (Type w)}
    (M : PortMatrix R X) : M.wire (𝟙 X) = M := by
  funext ⟨i, j⟩
  exact wire_of_bijection (𝟙 X) M id (Equiv.refl X.outVal)
    (fun i k ↦ vinp_id X (i, k)) (fun k ↦ voutp_id X k) i j

/-- Composition law for matrix wiring (Theorem 4.24):
`(M.wire φ).wire ψ = M.wire (φ ≫ ψ)`. -/
theorem wire_comp {R : Type r} [CompleteCommSemiring.{r, w} R] {X Y Z : Box (Type w)}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (M : PortMatrix R X) :
    (M.wire φ).wire ψ = M.wire (φ ≫ ψ) := by
  funext ⟨i, j⟩
  simp only [wire_apply]
  let e : (Σ l : {l : Y.outVal // voutp ψ l = j}, {k : X.outVal // voutp φ k = l.1}) ≃
      {k : X.outVal // voutp (φ ≫ ψ) k = j} :=
    { toFun := fun ⟨⟨l, hl⟩, ⟨k, hk⟩⟩ ↦ ⟨k, by rw [voutp_comp, hk, hl]⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨⟨voutp φ k, by rwa [← voutp_comp]⟩, ⟨k, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨l, hl⟩, ⟨k, hk⟩⟩
        refine Sigma.ext (Subtype.ext hk) ?_
        dsimp only at hk ⊢; subst hk; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let g : (Σ l : {l : Y.outVal // voutp ψ l = j}, {k : X.outVal // voutp φ k = l.1}) → R :=
    fun p ↦ M (vinp φ (vinp ψ (i, p.1.1), p.2.1), p.2.1)
  calc
    CompleteCommSemiring.sSum
        (fun l : {l : Y.outVal // voutp ψ l = j} ↦
          CompleteCommSemiring.sSum
            (fun k : {k : X.outVal // voutp φ k = l.1} ↦ g ⟨l, k⟩))
      = CompleteCommSemiring.sSum g := CompleteCommSemiring.sSum_sigma g
    _ = CompleteCommSemiring.sSum
          ((fun k : {k : X.outVal // voutp (φ ≫ ψ) k = j} ↦
            M (vinp (φ ≫ ψ) (i, k.1), k.1)) ∘ e) := by
        refine CompleteCommSemiring.sSum_congr fun ⟨⟨l, hl⟩, ⟨k, hk⟩⟩ ↦ ?_
        have hvin : vinp (φ ≫ ψ) (i, k) = vinp φ (vinp ψ (i, l), k) := by
          rw [vinp_comp, hk]
        exact congrArg (fun x ↦ M (x, k)) hvin.symm
    _ = CompleteCommSemiring.sSum
          (fun k : {k : X.outVal // voutp (φ ≫ ψ) k = j} ↦
            M (vinp (φ ≫ ψ) (i, k.1), k.1)) :=
        CompleteCommSemiring.sSum_equiv e _

/-- Parallel compatibility for matrix wiring (Theorem 4.24):
`(M₁.par M₂).wire (WiringDiagram.par φ₁ φ₂) = (M₁.wire φ₁).par (M₂.wire φ₂)`. -/
theorem wire_par {R : Type r} [CompleteCommSemiring.{r, w} R]
    {X₁ Y₁ X₂ Y₂ : Box (Type w)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (M₁ : PortMatrix R X₁) (M₂ : PortMatrix R X₂) :
    (M₁.par M₂).wire (WiringDiagram.par φ₁ φ₂) = (M₁.wire φ₁).par (M₂.wire φ₂) := by
  funext ⟨i, j⟩
  rw [wire_apply, par_apply, wire_apply, wire_apply, CompleteCommSemiring.sSum_mul_sSum]
  let e : {k : (X₁.par X₂).outVal // voutp (WiringDiagram.par φ₁ φ₂) k = j} ≃
      {k₁ : X₁.outVal // voutp φ₁ k₁ = (Y₁.parOutEquiv Y₂ j).1} ×
      {k₂ : X₂.outVal // voutp φ₂ k₂ = (Y₁.parOutEquiv Y₂ j).2} :=
    { toFun := fun ⟨k, hk⟩ ↦
        have h : (voutp φ₁ (X₁.parOutEquiv X₂ k).1, voutp φ₂ (X₁.parOutEquiv X₂ k).2) =
            Y₁.parOutEquiv Y₂ j := by
          have hv := voutp_par φ₁ φ₂ (X₁.parOutEquiv X₂ k).1 (X₁.parOutEquiv X₂ k).2
          rw [Prod.mk.eta, Equiv.symm_apply_apply, hk] at hv
          exact hv.symm
        (⟨(X₁.parOutEquiv X₂ k).1, congrArg Prod.fst h⟩,
         ⟨(X₁.parOutEquiv X₂ k).2, congrArg Prod.snd h⟩)
      invFun := fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦
        ⟨(X₁.parOutEquiv X₂).symm (k₁, k₂),
          (Y₁.parOutEquiv Y₂).injective (by rw [voutp_par, hk₁, hk₂, Prod.mk.eta])⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by dsimp only; rw [Prod.mk.eta, Equiv.symm_apply_apply])
      right_inv := fun ⟨⟨k₁, _⟩, ⟨k₂, _⟩⟩ ↦
        Prod.ext (Subtype.ext (congrArg Prod.fst ((X₁.parOutEquiv X₂).apply_symm_apply _)))
          (Subtype.ext (congrArg Prod.snd ((X₁.parOutEquiv X₂).apply_symm_apply _))) }
  have hfun : (fun k : {k : (X₁.par X₂).outVal // voutp (WiringDiagram.par φ₁ φ₂) k = j} ↦
      (M₁.par M₂) (vinp (WiringDiagram.par φ₁ φ₂) (i, k.1), k.1)) =
      (fun p : {k₁ : X₁.outVal // voutp φ₁ k₁ = (Y₁.parOutEquiv Y₂ j).1} ×
          {k₂ : X₂.outVal // voutp φ₂ k₂ = (Y₁.parOutEquiv Y₂ j).2} ↦
        M₁ (vinp φ₁ ((Y₁.parInEquiv Y₂ i).1, p.1.1), p.1.1) *
          M₂ (vinp φ₂ ((Y₁.parInEquiv Y₂ i).2, p.2.1), p.2.1)) ∘ e := by
    funext ⟨k, hk⟩
    have hvin := vinp_par φ₁ φ₂ (Y₁.parInEquiv Y₂ i).1 (Y₁.parInEquiv Y₂ i).2
      (X₁.parOutEquiv X₂ k).1 (X₁.parOutEquiv X₂ k).2
    have hvin' : X₁.parInEquiv X₂ (vinp (WiringDiagram.par φ₁ φ₂) (i, k)) =
        (vinp φ₁ ((Y₁.parInEquiv Y₂ i).1, (X₁.parOutEquiv X₂ k).1),
         vinp φ₂ ((Y₁.parInEquiv Y₂ i).2, (X₁.parOutEquiv X₂ k).2)) := by
      simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using hvin
    rw [par_apply, hvin']; rfl
  rw [hfun, CompleteCommSemiring.sSum_equiv]

/-! #### Partial trace (Eq. (8)) and bridge to `Matrix.partialTraceLeft` -/

/-- The `K`-partial trace `Tr^K_{I, J}(M)` of a `(K × I) × (K × J)`-matrix
(Eq. (8)). -/
def partialTrace {R : Type r} [CompleteCommSemiring.{r, w} R] {K I J : Type w}
    (M : (K × I) × (K × J) → R) : I × J → R :=
  fun p ↦ CompleteCommSemiring.sSum (fun k : K ↦ M ((k, p.1), (k, p.2)))

@[simp]
lemma partialTrace_apply {R : Type r} [CompleteCommSemiring.{r, w} R] {K I J : Type w}
    (M : (K × I) × (K × J) → R) (i : I) (j : J) :
    partialTrace M (i, j) = CompleteCommSemiring.sSum (fun k : K ↦ M ((k, i), (k, j))) := by rfl

/-- Bridge to `Matrix.partialTraceLeft` on finite square block matrices
(Eq. (8)). -/
theorem partialTrace_eq_partialTraceLeft {R : Type r} [CompleteCommSemiring.{r, w} R]
    {K I : Type w} [Fintype K] (Y : Matrix (K × I) (K × I) R) (i j : I) :
    partialTrace (fun p : (K × I) × (K × I) ↦ Y p.1 p.2) (i, j) =
      Matrix.partialTraceLeft Y i j := by
  rw [partialTrace_apply, CompleteCommSemiring.sSum_eq_finset_sum, Matrix.partialTraceLeft_apply]

/-! #### Serial composition (Example 4.22) and feedback partial trace (Example 4.23) -/

/-- The serial composition wiring diagram `(Box.ofSingle I J) ⊞ (Box.ofSingle J K) ⟶
Box.ofSingle I K` (Example 4.22). -/
def serialWiring (I J K : Type w) :
    (Box.ofSingle I J).par (Box.ofSingle J K) ⟶ Box.ofSingle I K :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch
        (fun _ ↦ TypedFinSet.inlPort (TypedFinSet.singlePort I))
        (fun _ ↦ TypedFinSet.inrPort (TypedFinSet.inlPort (TypedFinSet.singlePort J))))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))
    (TypedFinSetHom.of (fun _ ↦ TypedFinSet.inrPort (TypedFinSet.singlePort K)) (fun _ ↦ rfl))

lemma vinp_serialWiring {I J K : Type w}
    (i : (Box.ofSingle I K).inVal)
    (k : ((Box.ofSingle I J).par (Box.ofSingle J K)).outVal) :
    (Box.ofSingle I J).parInEquiv (Box.ofSingle J K) (vinp (serialWiring I J K) (i, k)) =
      (i, ((Box.ofSingle I J).parOutEquiv (Box.ofSingle J K) k).1) := by
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · rw [Box.parInEquiv_apply_fst]
    have h := vinp_apply_inlPort (serialWiring I J K) i k (TypedFinSet.inlPort p)
      (q := TypedFinSet.singlePort I) (by simp [serialWiring, TypedFinSetHom.of_apply]) rfl
    exact h.trans (by rw [TypedFinSet.eq_singlePort I p]; rfl)
  · rw [Box.parInEquiv_apply_snd]
    have h := vinp_apply_inrPort (serialWiring I J K) i k (TypedFinSet.inrPort p)
      (q := TypedFinSet.inlPort (TypedFinSet.singlePort J))
      (by simp [serialWiring, TypedFinSetHom.of_apply]) rfl
    exact h.trans (by rw [Box.parOutEquiv_apply_fst, TypedFinSet.eq_singlePort J p]; rfl)

lemma voutp_serialWiring {I J K : Type w}
    (k : ((Box.ofSingle I J).par (Box.ofSingle J K)).outVal) :
    voutp (serialWiring I J K) k = ((Box.ofSingle I J).parOutEquiv (Box.ofSingle J K) k).2 := by
  funext p
  have h := voutp_apply_of_eq (serialWiring I J K) k p
    (q := TypedFinSet.inrPort (TypedFinSet.singlePort K))
    (by
      dsimp only [serialWiring]
      rw [WiringDiagram.outHom_mkHom]
      exact TypedFinSetHom.of_apply _ _ p) rfl
  exact h.trans (by rw [Box.parOutEquiv_apply_snd, TypedFinSet.eq_singlePort K p]; rfl)

/-- Example 4.22: wiring the parallel product `M₁ ⊗ M₂` along
`serialWiring` recovers the usual matrix product `∑_{j ∈ J} M₁(i, j) * M₂(j, k)`. -/
theorem serial_works {R : Type r} [CompleteCommSemiring.{r, w} R] {I J K : Type w}
    (M₁ : I × J → R) (M₂ : J × K → R) (i : I) (k : K) :
    (((ofSingle M₁).par (ofSingle M₂)).wire (serialWiring I J K))
      ((typeProdSingleEquiv I).symm i, (typeProdSingleEquiv K).symm k) =
      CompleteCommSemiring.sSum (fun j : J ↦ M₁ (i, j) * M₂ (j, k)) := by
  rw [wire_apply]
  let e : J ≃ {x : ((Box.ofSingle I J).par (Box.ofSingle J K)).outVal //
      voutp (serialWiring I J K) x = (typeProdSingleEquiv K).symm k} :=
    { toFun := fun j ↦
        ⟨((Box.ofSingle I J).parOutEquiv (Box.ofSingle J K)).symm
            ((typeProdSingleEquiv J).symm j, (typeProdSingleEquiv K).symm k),
          by rw [voutp_serialWiring, Equiv.apply_symm_apply]⟩
      invFun := fun ⟨x, _⟩ ↦
        typeProdSingleEquiv J (((Box.ofSingle I J).parOutEquiv (Box.ofSingle J K) x).1)
      left_inv := fun j ↦ by simp
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        apply ((Box.ofSingle I J).parOutEquiv (Box.ofSingle J K)).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (Equiv.symm_apply_apply _ _) (hx.symm.trans (voutp_serialWiring x)) }
  rw [← CompleteCommSemiring.sSum_equiv e]
  refine CompleteCommSemiring.sSum_congr fun j ↦ ?_
  dsimp only [Function.comp_apply, e]
  rw [par_apply, vinp_serialWiring, ofSingle_apply, ofSingle_apply]
  simp

/-- For finite middle index `J`, `serial_works` matches Mathlib's `Matrix.mul`. -/
theorem serial_works_eq_matrix_mul {R : Type r} [CompleteCommSemiring.{r, w} R]
    {I J K : Type w} [Fintype J] (A₁ : Matrix I J R) (A₂ : Matrix J K R) (i : I) (k : K) :
    (((ofSingle (fun p : I × J ↦ A₁ p.1 p.2)).par
        (ofSingle (fun p : J × K ↦ A₂ p.1 p.2))).wire (serialWiring I J K))
      ((typeProdSingleEquiv I).symm i, (typeProdSingleEquiv K).symm k) =
      (A₁ * A₂) i k := by
  rw [serial_works, CompleteCommSemiring.sSum_eq_finset_sum, Matrix.mul_apply]

/-- The feedback wiring diagram `(Box.ofSingle K K) ⊞ (Box.ofSingle I J) ⟶ Box.ofSingle I J`
connecting the `K`-output port back to the `K`-input port
(Example 4.23). -/
def feedbackWiring (K I J : Type w) :
    (Box.ofSingle K K).par (Box.ofSingle I J) ⟶ Box.ofSingle I J :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch
        (fun _ ↦ TypedFinSet.inrPort (TypedFinSet.inlPort (TypedFinSet.singlePort K)))
        (fun _ ↦ TypedFinSet.inlPort (TypedFinSet.singlePort I)))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))
    (TypedFinSetHom.of (fun _ ↦ TypedFinSet.inrPort (TypedFinSet.singlePort J)) (fun _ ↦ rfl))

lemma vinp_feedbackWiring {K I J : Type w}
    (i : (Box.ofSingle I J).inVal)
    (x : ((Box.ofSingle K K).par (Box.ofSingle I J)).outVal) :
    (Box.ofSingle K K).parInEquiv (Box.ofSingle I J) (vinp (feedbackWiring K I J) (i, x)) =
      (((Box.ofSingle K K).parOutEquiv (Box.ofSingle I J) x).1, i) := by
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · rw [Box.parInEquiv_apply_fst]
    have h := vinp_apply_inrPort (feedbackWiring K I J) i x (TypedFinSet.inlPort p)
      (q := TypedFinSet.inlPort (TypedFinSet.singlePort K))
      (by simp [feedbackWiring, TypedFinSetHom.of_apply]) rfl
    exact h.trans (by rw [Box.parOutEquiv_apply_fst, TypedFinSet.eq_singlePort K p]; rfl)
  · rw [Box.parInEquiv_apply_snd]
    have h := vinp_apply_inlPort (feedbackWiring K I J) i x (TypedFinSet.inrPort p)
      (q := TypedFinSet.singlePort I) (by simp [feedbackWiring, TypedFinSetHom.of_apply]) rfl
    exact h.trans (by rw [TypedFinSet.eq_singlePort I p]; rfl)

lemma voutp_feedbackWiring {K I J : Type w}
    (x : ((Box.ofSingle K K).par (Box.ofSingle I J)).outVal) :
    voutp (feedbackWiring K I J) x = ((Box.ofSingle K K).parOutEquiv (Box.ofSingle I J) x).2 := by
  funext p
  have h := voutp_apply_of_eq (feedbackWiring K I J) x p
    (q := TypedFinSet.inrPort (TypedFinSet.singlePort J))
    (by
      dsimp only [feedbackWiring]
      rw [WiringDiagram.outHom_mkHom]
      exact TypedFinSetHom.of_apply _ _ p) rfl
  exact h.trans (by rw [Box.parOutEquiv_apply_snd, TypedFinSet.eq_singlePort J p]; rfl)

/-- Example 4.23: wiring a `(K × I, K × J)`-port matrix along
`feedbackWiring` recovers the `K`-partial trace `partialTrace`. -/
theorem trace_works {R : Type r} [CompleteCommSemiring.{r, w} R] {K I J : Type w}
    (M : (K × I) × (K × J) → R) (i : I) (j : J) :
    let Mbox : PortMatrix R ((Box.ofSingle K K).par (Box.ofSingle I J)) :=
      fun p ↦
        M ((typeProdSingleEquiv K ((Box.ofSingle K K).parInEquiv (Box.ofSingle I J) p.1).1,
            typeProdSingleEquiv I ((Box.ofSingle K K).parInEquiv (Box.ofSingle I J) p.1).2),
           (typeProdSingleEquiv K ((Box.ofSingle K K).parOutEquiv (Box.ofSingle I J) p.2).1,
            typeProdSingleEquiv J ((Box.ofSingle K K).parOutEquiv (Box.ofSingle I J) p.2).2))
    (Mbox.wire (feedbackWiring K I J))
      ((typeProdSingleEquiv I).symm i, (typeProdSingleEquiv J).symm j) =
      partialTrace M (i, j) := by
  intro Mbox
  rw [wire_apply, partialTrace_apply]
  let e : K ≃ {x : ((Box.ofSingle K K).par (Box.ofSingle I J)).outVal //
      voutp (feedbackWiring K I J) x = (typeProdSingleEquiv J).symm j} :=
    { toFun := fun k ↦
        ⟨((Box.ofSingle K K).parOutEquiv (Box.ofSingle I J)).symm
            ((typeProdSingleEquiv K).symm k, (typeProdSingleEquiv J).symm j),
          by rw [voutp_feedbackWiring, Equiv.apply_symm_apply]⟩
      invFun := fun ⟨x, _⟩ ↦
        typeProdSingleEquiv K (((Box.ofSingle K K).parOutEquiv (Box.ofSingle I J) x).1)
      left_inv := fun k ↦ by simp
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        apply ((Box.ofSingle K K).parOutEquiv (Box.ofSingle I J)).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (Equiv.symm_apply_apply _ _) (hx.symm.trans (voutp_feedbackWiring x)) }
  rw [← CompleteCommSemiring.sSum_equiv e]
  refine CompleteCommSemiring.sSum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply, e, Mbox]
  rw [vinp_feedbackWiring]
  simp

/-! #### Coherence identities for `MatFunctor` -/

private def matAssocOutEquiv (X Y Z : Box (Type w)) :
    ((X ⊗ Y) ⊗ Z).outVal ≃ (X ⊗ (Y ⊗ Z)).outVal :=
  ((Box.parOutEquiv (X ⊗ Y) Z).trans (Equiv.prodCongr (Box.parOutEquiv X Y) (Equiv.refl _))).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Box.parOutEquiv Y Z).symm).trans
        (Box.parOutEquiv X (Y ⊗ Z)).symm))

private def matAssocInFun (X Y Z : Box (Type w)) (i : (X ⊗ (Y ⊗ Z)).inVal) :
    ((X ⊗ Y) ⊗ Z).inVal :=
  (Box.parInEquiv (X ⊗ Y) Z).symm
    ((Box.parInEquiv X Y).symm ((Box.parInEquiv X (Y ⊗ Z) i).1,
      (Box.parInEquiv Y Z (Box.parInEquiv X (Y ⊗ Z) i).2).1),
     (Box.parInEquiv Y Z (Box.parInEquiv X (Y ⊗ Z) i).2).2)

private lemma wire_associator {R : Type r} [CompleteCommSemiring.{r, w} R]
    {X Y Z : Box (Type w)} (M₁ : PortMatrix R X) (M₂ : PortMatrix R Y) (M₃ : PortMatrix R Z) :
    ((M₁.par M₂).par M₃).wire (α_ X Y Z).hom = M₁.par (M₂.par M₃) := by
  funext ⟨i, j⟩
  rw [wire_of_bijection (α_ X Y Z).hom ((M₁.par M₂).par M₃)
    (matAssocInFun X Y Z) (matAssocOutEquiv X Y Z)
    (fun i w ↦ by
      obtain ⟨⟨x, yz⟩, rfl⟩ := (Box.parInEquiv X (Y ⊗ Z)).symm.surjective i
      obtain ⟨⟨y, z⟩, rfl⟩ := (Box.parInEquiv Y Z).symm.surjective yz
      simpa [matAssocInFun] using vinp_associator_hom_apply x y z w)
    (fun k ↦ by
      obtain ⟨⟨xy, z⟩, rfl⟩ := (Box.parOutEquiv (X ⊗ Y) Z).symm.surjective k
      obtain ⟨⟨x, y⟩, rfl⟩ := (Box.parOutEquiv X Y).symm.surjective xy
      simpa [matAssocOutEquiv] using voutp_associator_hom x y z) i j]
  simp [par, matAssocInFun, matAssocOutEquiv, mul_assoc]
  rfl

private def matLeftUnitorOutEquiv (X : Box (Type w)) :
    ((𝟙_ (Box (Type w))) ⊗ X).outVal ≃ X.outVal :=
  (Box.parOutEquiv (Box.closed (Type w)) X).trans
    ((Equiv.prodCongr typeProdEmptyEquiv.{w, 1} (Equiv.refl _)).trans (Equiv.punitProd _))

private def matLeftUnitorInFun (X : Box (Type w)) (i : X.inVal) :
    ((𝟙_ (Box (Type w))) ⊗ X).inVal :=
  (Box.parInEquiv (Box.closed (Type w)) X).symm (typeProdEmptyEquiv.{w, 1}.symm PUnit.unit, i)

private lemma wire_leftUnitor {R : Type r} [CompleteCommSemiring.{r, w} R]
    {X : Box (Type w)} (M : PortMatrix R X) :
    (PortMatrix.unit.par M).wire (λ_ X).hom = M := by
  funext ⟨i, j⟩
  rw [wire_of_bijection (λ_ X).hom (PortMatrix.unit.par M)
    (matLeftUnitorInFun X) (matLeftUnitorOutEquiv X)
    (fun i w ↦ vinp_leftUnitor_hom_apply i w)
    (fun k ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := (Box.parOutEquiv (Box.closed (Type w)) X).symm.surjective k
      have he : e = typeProdEmptyEquiv.{w, 1}.symm PUnit.unit :=
        funext fun p ↦ TypedFinSet.emptyElim p
      subst he
      simpa [matLeftUnitorOutEquiv] using voutp_leftUnitor_hom_apply x) i j]
  simp [par, unit, matLeftUnitorInFun, matLeftUnitorOutEquiv]

private def matRightUnitorOutEquiv (X : Box (Type w)) :
    (X ⊗ (𝟙_ (Box (Type w)))).outVal ≃ X.outVal :=
  (Box.parOutEquiv X (Box.closed (Type w))).trans
    ((Equiv.prodCongr (Equiv.refl _) typeProdEmptyEquiv.{w, 1}).trans (Equiv.prodPUnit _))

private def matRightUnitorInFun (X : Box (Type w)) (i : X.inVal) :
    (X ⊗ (𝟙_ (Box (Type w)))).inVal :=
  (Box.parInEquiv X (Box.closed (Type w))).symm (i, typeProdEmptyEquiv.{w, 1}.symm PUnit.unit)

private lemma wire_rightUnitor {R : Type r} [CompleteCommSemiring.{r, w} R]
    {X : Box (Type w)} (M : PortMatrix R X) :
    (M.par PortMatrix.unit).wire (ρ_ X).hom = M := by
  funext ⟨i, j⟩
  rw [wire_of_bijection (ρ_ X).hom (M.par PortMatrix.unit)
    (matRightUnitorInFun X) (matRightUnitorOutEquiv X)
    (fun i w ↦ vinp_rightUnitor_hom_apply i w)
    (fun k ↦ by
      obtain ⟨⟨x, e⟩, rfl⟩ := (Box.parOutEquiv X (Box.closed (Type w))).symm.surjective k
      have he : e = typeProdEmptyEquiv.{w, 1}.symm PUnit.unit :=
        funext fun p ↦ TypedFinSet.emptyElim p
      subst he
      simpa [matRightUnitorOutEquiv] using voutp_rightUnitor_hom_apply x) i j]
  simp [par, unit, matRightUnitorInFun, matRightUnitorOutEquiv]

private def matBraidingOutEquiv (X Y : Box (Type w)) :
    (X ⊗ Y).outVal ≃ (Y ⊗ X).outVal :=
  (Box.parOutEquiv X Y).trans ((Equiv.prodComm _ _).trans (Box.parOutEquiv Y X).symm)

private def matBraidingInFun (X Y : Box (Type w)) (i : (Y ⊗ X).inVal) :
    (X ⊗ Y).inVal :=
  (Box.parInEquiv X Y).symm ((Box.parInEquiv Y X i).2, (Box.parInEquiv Y X i).1)

private lemma wire_braiding {R : Type r} [CompleteCommSemiring.{r, w} R]
    {X Y : Box (Type w)} (M₁ : PortMatrix R X) (M₂ : PortMatrix R Y) :
    (M₁.par M₂).wire (β_ X Y).hom = M₂.par M₁ := by
  funext ⟨i, j⟩
  rw [wire_of_bijection (β_ X Y).hom (M₁.par M₂)
    (matBraidingInFun X Y) (matBraidingOutEquiv X Y)
    (fun i w ↦ by
      obtain ⟨⟨y, x⟩, rfl⟩ := (Box.parInEquiv Y X).symm.surjective i
      simpa [matBraidingInFun] using vinp_braiding_hom_apply x y w)
    (fun k ↦ by
      obtain ⟨⟨x, y⟩, rfl⟩ := (Box.parOutEquiv X Y).symm.surjective k
      simpa [matBraidingOutEquiv] using voutp_braiding_hom_apply x y) i j]
  simp [par, matBraidingInFun, matBraidingOutEquiv, mul_comm]

end PortMatrix

/-- The symmetric monoidal matrix functor `Mat_R : Box (Type w) ⥤ Type (max (w + 1) r)`
(Theorem 4.24). -/
@[expose] def MatFunctor (R : Type r) [CompleteCommSemiring.{r, w} R] :
    Box (Type w) ⥤ Type (max (w + 1) r) where
  obj X := ULift.{w + 1} (PortMatrix R X)
  map φ := ↾fun M ↦ ULift.up (M.down.wire φ)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro ⟨M⟩
    exact congrArg ULift.up (PortMatrix.wire_id M)
  map_comp φ ψ := by
    apply ConcreteCategory.hom_ext
    intro ⟨M⟩
    exact congrArg ULift.up (PortMatrix.wire_comp φ ψ M).symm

@[simp]
lemma MatFunctor_obj (R : Type r) [CompleteCommSemiring.{r, w} R] (X : Box (Type w)) :
    (MatFunctor.{r, w} R).obj X = ULift.{w + 1} (PortMatrix R X) := rfl

@[simp]
lemma MatFunctor_map (R : Type r) [CompleteCommSemiring.{r, w} R]
    {X Y : Box (Type w)} (φ : X ⟶ Y) :
    (MatFunctor.{r, w} R).map φ = ↾fun M : ULift.{w + 1} (PortMatrix R X) ↦
      ULift.up (M.down.wire φ) := rfl

/-- Lax monoidal structure on `MatFunctor` (Theorem 4.24). -/
instance instLaxMonoidalMatFunctor (R : Type r) [CompleteCommSemiring.{r, w} R] :
    (MatFunctor.{r, w} R).LaxMonoidal where
  ε := ↾fun _ ↦ ULift.up PortMatrix.unit
  μ _ _ := ↾fun p ↦ ULift.up (p.1.down.par p.2.down)
  μ_natural_left {X Y} φ X' := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨M₁⟩, ⟨M₂⟩⟩
    exact congrArg ULift.up ((PortMatrix.wire_par φ (𝟙 X') M₁ M₂).trans
      (congrArg (PortMatrix.par (M₁.wire φ)) (PortMatrix.wire_id M₂))).symm
  μ_natural_right {X' Y} Z φ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨M₁⟩, ⟨M₂⟩⟩
    exact congrArg ULift.up ((PortMatrix.wire_par (𝟙 Z) φ M₁ M₂).trans
      (congrArg (fun M ↦ M.par (M₂.wire φ)) (PortMatrix.wire_id M₁))).symm
  associativity X Y Z := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟨M₁⟩, ⟨M₂⟩⟩, ⟨M₃⟩⟩
    exact congrArg ULift.up (PortMatrix.wire_associator M₁ M₂ M₃)
  left_unitality X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨_, ⟨M⟩⟩
    exact congrArg ULift.up (PortMatrix.wire_leftUnitor M).symm
  right_unitality X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨M⟩, _⟩
    exact congrArg ULift.up (PortMatrix.wire_rightUnitor M).symm

@[simp]
lemma laxMonoidal_MatFunctor_ε (R : Type r) [CompleteCommSemiring.{r, w} R] :
    Functor.LaxMonoidal.ε (MatFunctor.{r, w} R) = ↾fun _ ↦ ULift.up PortMatrix.unit := by rfl

@[simp]
lemma laxMonoidal_MatFunctor_μ (R : Type r) [CompleteCommSemiring.{r, w} R]
    (X₁ X₂ : Box (Type w)) :
    Functor.LaxMonoidal.μ (MatFunctor.{r, w} R) X₁ X₂ =
      ↾fun p : ULift.{w + 1} (PortMatrix R X₁) × ULift.{w + 1} (PortMatrix R X₂) ↦
        ULift.up (p.1.down.par p.2.down) := by rfl

/-- Theorem 4.24: `Mat_R : Box (Type w) ⥤ Type (max (w + 1) r)`
is a symmetric monoidal (lax braided) functor. -/
instance instLaxBraidedMatFunctor (R : Type r) [CompleteCommSemiring.{r, w} R] :
    (MatFunctor.{r, w} R).LaxBraided where
  braided X Y := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨M₁⟩, ⟨M₂⟩⟩
    exact congrArg ULift.up (PortMatrix.wire_braiding M₁ M₂)

/-! ### 3. Cardinality Transformation `# : MatS ⟶ Mat` (Theorem 4.40) -/

namespace SetMatrix

/-- Entrywise cardinality `PortMatrix ENat X` of a matrix of sets `M : SetMatrix X`. -/
noncomputable def cardPortMatrix {X : Box (Type w)} (M : SetMatrix X) : PortMatrix ENat X :=
  fun p ↦ ENat.card (M p)

@[simp]
lemma cardPortMatrix_apply {X : Box (Type w)} (M : SetMatrix X) (i : X.inVal) (j : X.outVal) :
    M.cardPortMatrix (i, j) = ENat.card (M (i, j)) := by rfl

lemma cardPortMatrix_unit :
    SetMatrix.unit.{w}.cardPortMatrix = PortMatrix.unit.{0, w} := by
  funext ⟨i, j⟩
  simp [cardPortMatrix_apply, PortMatrix.unit_apply]

lemma cardPortMatrix_par {X₁ X₂ : Box (Type w)} (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂) :
    (M₁.par M₂).cardPortMatrix = M₁.cardPortMatrix.par M₂.cardPortMatrix := by
  funext ⟨i, j⟩
  simp only [cardPortMatrix_apply, SetMatrix.par_apply, PortMatrix.par_apply, ENat.card_prod]

lemma cardPortMatrix_wire {X Y : Box (Type w)} (φ : X ⟶ Y) (M : SetMatrix X) :
    (M.wire φ).cardPortMatrix = M.cardPortMatrix.wire φ := by
  funext ⟨i, j⟩
  rw [cardPortMatrix_apply, SetMatrix.wire_apply, PortMatrix.wire_apply, enat_card_sigma]
  rfl

end SetMatrix

/-- Cardinality map `MatSQuot X → ULift (PortMatrix ENat X)`
(Theorem 4.40). -/
noncomputable def cardMatSMap {X : Box (Type w)} (m : MatSQuot X) :
    ULift.{w + 1} (PortMatrix ENat X) :=
  ULift.up fun p ↦ m.encard p.1 p.2

@[simp]
lemma cardMatSMap_mk {X : Box (Type w)} (M : SetMatrix X) :
    cardMatSMap (MatSQuot.mk M) = ULift.up M.cardPortMatrix := by
  apply congrArg ULift.up
  funext ⟨i, j⟩
  exact MatSQuot.encard_mk M i j

/-- Natural transformation `# : MatSFunctor ⟶ MatFunctor ENat` taking entrywise cardinalities
(Theorem 4.40). -/
noncomputable def cardMatS : MatSFunctor.{w} ⟶ MatFunctor.{0, w} ENat where
  app _ := ↾cardMatSMap
  naturality _ _ φ := by
    ext m
    obtain ⟨M, rfl⟩ := MatSQuot.exists_mk m
    change cardMatSMap (MatSQuot.wire φ (MatSQuot.mk M)) =
      ULift.up ((cardMatSMap (MatSQuot.mk M)).down.wire φ)
    rw [MatSQuot.wire_mk, cardMatSMap_mk, cardMatSMap_mk]
    exact congrArg ULift.up (SetMatrix.cardPortMatrix_wire φ M)

@[simp]
lemma cardMatS_app (X : Box (Type w)) : cardMatS.{w}.app X = ↾cardMatSMap := by rfl

private lemma matSQuot_unit_eq : MatSQuot.unit.{w} = MatSQuot.mk SetMatrix.unit.{w} := by
  have hu := NatTrans.IsMonoidal.unit (τ := ststSetDS.{w})
  rw [laxMonoidal_DSFunctor_ε, laxMonoidal_MatSFunctor_ε, ststSetDS_app] at hu
  have h1 : ststSetDSMap DSQuot.unit.{w} = MatSQuot.unit.{w} :=
    congrArg (fun f ↦ f PUnit.unit) hu
  have hlu := Functor.LaxMonoidal.left_unitality DSFunctor.{w} (Box.closed (Type w))
  rw [laxMonoidal_DSFunctor_ε, laxMonoidal_DSFunctor_μ, DSFunctor_map] at hlu
  have hdu : DSQuot.unit.{w} = DSQuot.mk DiscreteSystem.unit.{w} := by
    have hunit : DSQuot.mk DiscreteSystem.unit.{w} =
        DSQuot.wire (λ_ (Box.closed (Type w))).hom
          (DSQuot.par DSQuot.unit.{w} (DSQuot.mk DiscreteSystem.unit.{w})) :=
      congrArg (fun f ↦ f (PUnit.unit, DSQuot.mk DiscreteSystem.unit.{w})) hlu
    obtain ⟨G, hGq⟩ := DSQuot.exists_mk DSQuot.unit.{w}
    have hG := hunit
    rw [← hGq] at hG ⊢
    rw [DSQuot.par_mk, DSQuot.wire_mk] at hG
    obtain ⟨e⟩ := DSQuot.mk_eq_iff.mp hG.symm
    exact DSQuot.sound
      { equiv := (Equiv.prodPUnit G.State).symm.trans e.equiv
        readout_eq := fun _ ↦ funext fun p ↦ TypedFinSet.emptyElim p
        update_eq := fun _ _ ↦ rfl }
  rw [hdu, ststSetDSMap_mk] at h1
  exact h1.symm.trans (MatSQuot.sound DiscreteSystem.steadyStateMatrixUnitIso.symm)

/-- Theorem 4.40 (`# : MatS → Mat` part):
`cardMatS : MatSFunctor ⟶ MatFunctor ENat` is a monoidal natural transformation. -/
instance instIsMonoidalCardMatS : NatTrans.IsMonoidal cardMatS.{w} where
  unit := by
    rw [laxMonoidal_MatSFunctor_ε, laxMonoidal_MatFunctor_ε, cardMatS_app]
    ext _
    change cardMatSMap MatSQuot.unit.{w} = ULift.up PortMatrix.unit.{0, w}
    rw [matSQuot_unit_eq, cardMatSMap_mk]
    exact congrArg ULift.up SetMatrix.cardPortMatrix_unit
  tensor X₁ X₂ := by
    rw [laxMonoidal_MatSFunctor_μ, laxMonoidal_MatFunctor_μ, cardMatS_app, cardMatS_app,
      cardMatS_app]
    ext ⟨m₁, m₂⟩
    obtain ⟨M₁, rfl⟩ := MatSQuot.exists_mk m₁
    obtain ⟨M₂, rfl⟩ := MatSQuot.exists_mk m₂
    change cardMatSMap (MatSQuot.par (MatSQuot.mk M₁) (MatSQuot.mk M₂)) =
      ULift.up ((cardMatSMap (MatSQuot.mk M₁)).down.par (cardMatSMap (MatSQuot.mk M₂)).down)
    rw [MatSQuot.par_mk, cardMatSMap_mk, cardMatSMap_mk, cardMatSMap_mk]
    exact congrArg ULift.up (SetMatrix.cardPortMatrix_par M₁ M₂)

/-! ### 4. Steady-State Matrices for Discrete Systems (Theorem 4.29) -/

namespace DiscreteSystem

/-- Steady-state port matrix `Stst(F) : PortMatrix ENat X` of a discrete system `F`
(Definition 2.28, Definition 4.28, Eq. (24)). -/
noncomputable def steadyStatePortMatrix {X : Box (Type w)} (F : DiscreteSystem X) :
    PortMatrix ENat X :=
  fun p ↦ F.steadyStateCount p.1 p.2

@[simp]
lemma steadyStatePortMatrix_apply {X : Box (Type w)} (F : DiscreteSystem X)
    (i : X.inVal) (j : X.outVal) :
    F.steadyStatePortMatrix (i, j) = F.steadyStateCount i j := by rfl

lemma steadyStatePortMatrix_eq_cardPortMatrix {X : Box (Type w)} (F : DiscreteSystem X) :
    F.steadyStatePortMatrix = F.steadyStateMatrix.cardPortMatrix := by
  funext ⟨i, j⟩
  rw [steadyStatePortMatrix_apply, steadyStateCount_eq_encard, SetMatrix.cardPortMatrix_apply,
    steadyStateMatrix_apply, ENat.card_coe_set_eq]

lemma steadyStatePortMatrix_unit :
    DiscreteSystem.unit.{w}.steadyStatePortMatrix = PortMatrix.unit.{0, w} := by
  funext ⟨i, j⟩
  rw [steadyStatePortMatrix_eq_cardPortMatrix, SetMatrix.cardPortMatrix_apply,
    ← ENat.card_congr (steadyStateMatrixUnitIso.equiv i j),
    ← SetMatrix.cardPortMatrix_apply, SetMatrix.cardPortMatrix_unit]

/-- Parallel compositionality of discrete steady-state port matrices
(Theorem 4.29). -/
lemma steadyStatePortMatrix_par {X₁ X₂ : Box (Type w)}
    (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂) :
    (F₁.par F₂).steadyStatePortMatrix =
      F₁.steadyStatePortMatrix.par F₂.steadyStatePortMatrix := by
  funext ⟨i, j⟩
  rw [steadyStatePortMatrix_eq_cardPortMatrix, SetMatrix.cardPortMatrix_apply,
    ← ENat.card_congr ((steadyStateMatrixParIso F₁ F₂).equiv i j),
    ← SetMatrix.cardPortMatrix_apply, SetMatrix.cardPortMatrix_par,
    steadyStatePortMatrix_eq_cardPortMatrix, steadyStatePortMatrix_eq_cardPortMatrix]

/-- Wiring compositionality of discrete steady-state port matrices
(Theorem 4.29). -/
lemma steadyStatePortMatrix_wire {X Y : Box (Type w)} (φ : X ⟶ Y) (F : DiscreteSystem X) :
    (F.wire φ).steadyStatePortMatrix = F.steadyStatePortMatrix.wire φ := by
  funext ⟨i, j⟩
  rw [steadyStatePortMatrix_eq_cardPortMatrix, SetMatrix.cardPortMatrix_apply,
    ← ENat.card_congr ((steadyStateMatrixWireIso φ F).equiv i j),
    ← SetMatrix.cardPortMatrix_apply, SetMatrix.cardPortMatrix_wire,
    steadyStatePortMatrix_eq_cardPortMatrix]

end DiscreteSystem

/-- Steady-state port matrix of an isomorphism class `q : DSQuot X`. -/
noncomputable def DSQuot.steadyStatePortMatrix {X : Box (Type w)} (q : DSQuot X) :
    PortMatrix ENat X :=
  fun p ↦ q.steadyStateCount p.1 p.2

@[simp]
lemma DSQuot.steadyStatePortMatrix_mk {X : Box (Type w)} (F : DiscreteSystem X) :
    (DSQuot.mk F).steadyStatePortMatrix = F.steadyStatePortMatrix := by
  funext ⟨i, j⟩
  exact DSQuot.steadyStateCount_mk F i j

/-- Natural transformation `Stst : DSFunctor ⟶ MatFunctor ENat` sending each discrete dynamical
system to its steady-state count matrix (Section 1.1, Definition 2.28; Theorem 4.29). -/
noncomputable def ststDS : DSFunctor.{w} ⟶ MatFunctor.{0, w} ENat where
  app _ := ↾fun q ↦ ULift.up q.steadyStatePortMatrix
  naturality _ _ φ := by
    ext q
    obtain ⟨F, rfl⟩ := DSQuot.exists_mk q
    change ULift.up (DSQuot.wire φ (DSQuot.mk F)).steadyStatePortMatrix =
      ULift.up ((DSQuot.mk F).steadyStatePortMatrix.wire φ)
    rw [DSQuot.wire_mk, DSQuot.steadyStatePortMatrix_mk, DSQuot.steadyStatePortMatrix_mk]
    exact congrArg ULift.up (DiscreteSystem.steadyStatePortMatrix_wire φ F)

@[simp]
lemma ststDS_app (X : Box (Type w)) :
    ststDS.{w}.app X = ↾fun q : DSQuot X ↦ ULift.up q.steadyStatePortMatrix := by rfl

/-- Theorem 4.40: the commuting triangle
`StstS ≫ # = Stst` of monoidal natural transformations. -/
theorem ststSetDS_comp_cardMatS :
    ststSetDS.{w} ≫ cardMatS.{w} = ststDS.{w} := by
  ext X q
  rw [NatTrans.comp_app, ststSetDS_app, cardMatS_app, ststDS_app]
  change cardMatSMap (ststSetDSMap q) = ULift.up q.steadyStatePortMatrix
  apply congrArg ULift.up
  funext ⟨i, j⟩
  exact MatSQuot.encard_ststSetDS q i j

/-- Theorem 4.29: `ststDS : DSFunctor ⟶ MatFunctor ENat` is a
monoidal natural transformation. -/
instance instIsMonoidalStstDS : NatTrans.IsMonoidal ststDS.{w} := by
  rw [← ststSetDS_comp_cardMatS]
  infer_instance

end Papers.arxiv_1512_00802
