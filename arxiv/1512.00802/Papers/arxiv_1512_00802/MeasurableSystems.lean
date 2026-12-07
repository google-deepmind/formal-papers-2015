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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_1512_00802.WiringDepProd

/-!
# Open Measurable Dynamical Systems and Symmetric Monoidal Wiring Functor

Formalizes Section 2.2 and the measurable-system definitions, preparation lemma,
parallel composition, wiring, and symmetric monoidal functor from Chapters 4 and 5 of David I.
Spivak, *The steady states of coupled dynamical systems compose according to matrix arithmetic*
(`arXiv:1512.00802v2`), proved under standard Lean axioms.

## Main declarations

- `CSMeasCat`, `CSMeasHom`, `instCategoryCSMeasCat`, `csMeasCarrier`, `csMeasBoxIn`, `csMeasBoxOut`
- `countablySeparated_of_secondCountable_t2`, `countablySeparated_prod`, `countablySeparated_pi`,
  `measurableSet_singleton_of_countablySeparated`, `measurableSet_diagonal_of_countablySeparated`,
  `measurableSet_fixedPoints_of_countablySeparated` (Proposition 2.12)
- `measurableSet_readout_eq_and_update_fixed` (Lemma 4.30)
- `MeasurableSystem`, `MeasurableSystem.steadyStateSet`,
  `MeasurableSystem.measurableSet_steadyStateSet`, `MeasurableSystem.steadyStateMeasure`
- `MeasurableSystem.unit`, `MeasurableSystem.par`, `MeasurableSystem.wire`,
  `MeasurableSystem.wire_id`, `MeasurableSystem.wire_comp`, `MeasurableSystem.wire_par`
- `MeasurableSystem.Iso`, `MeasurableSystem.isoParAssoc`, `MeasurableSystem.isoLeftUnit`,
  `MeasurableSystem.isoRightUnit`, `MeasurableSystem.isoBraiding`
- `MSQuot`, `MSFunctor`, `instLaxMonoidalMSFunctor`, `instLaxBraidedMSFunctor`

## Source correspondence

- Definition 2.11 (`DS--Invariant.tex:658-666`): `CSMeasCat`, `CSMeasHom`.
- Proposition 2.12 (`DS--Invariant.tex:670-690`): parts (1)-(5) in Section 1.
- Definition 2.13, Definition 4.2 (`DS--Invariant.tex:692-710`, `1701-1714`):
  `MeasurableSystem`, `MeasurableSystem.ofSingle`, `boxOfCountable`.
- Remark 4.7, Definition 4.13, Theorem 4.14
  (`DS--Invariant.tex:1775-1779`, `1867-1891`): `unit`, `par`, `wire`, `MSQuot`, `MSFunctor`.
- Lemma 4.30 and steady-state measure (`DS--Invariant.tex:2244-2268`):
  `measurableSet_readout_eq_and_update_fixed`, `steadyStateSet`, `steadyStateMeasure`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory MeasureTheory

universe u v w

/-! ### 1. Properties of Countably-Separated Measurable Spaces (Proposition 2.12) -/

/-- Proposition 2.12 (1): every second-countable Hausdorff topological space
with its Borel σ-algebra is a countably-separated measurable space. -/
theorem countablySeparated_of_secondCountable_t2 (T : Type u)
    [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] :
    MeasurableSpace.CountablySeparated T := by
  rw [MeasurableSpace.countablySeparated_def]
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis T
  refine ⟨⟨b, hb_count, fun s hs ↦ (hb_basis.isOpen hs).measurableSet, ?_⟩⟩
  intro x _ y _ hxy
  by_contra hne
  obtain ⟨U, V, hU, _, hxU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨W, hWb, hxW, hWU⟩ := hb_basis.isOpen_iff.mp hU x hxU
  exact Set.disjoint_left.mp hUV (hWU ((hxy W hWb).mp hxW)) hyV

/-- Proposition 2.12 (2a): binary product of
countably-separated measurable spaces. -/
theorem countablySeparated_prod (α : Type u) (β : Type v)
    [MeasurableSpace α] [MeasurableSpace β]
    [hα : MeasurableSpace.CountablySeparated α] [hβ : MeasurableSpace.CountablySeparated β] :
    MeasurableSpace.CountablySeparated (α × β) := by
  rw [MeasurableSpace.countablySeparated_def] at hα hβ ⊢
  rcases hα with ⟨S, hSc, hSm, hS⟩
  rcases hβ with ⟨T, hTc, hTm, hT⟩
  refine ⟨⟨(fun s : Set α ↦ Prod.fst ⁻¹' s) '' S ∪ (fun t : Set β ↦ Prod.snd ⁻¹' t) '' T,
    (hSc.image _).union (hTc.image _), ?_, ?_⟩⟩
  · rintro r (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact measurable_fst (hSm s hs)
    · exact measurable_snd (hTm t ht)
  · intro x _ y _ hxy
    ext
    · exact hS x.1 trivial y.1 trivial fun s hs ↦ hxy _ (Or.inl ⟨s, hs, rfl⟩)
    · exact hT x.2 trivial y.2 trivial fun t ht ↦ hxy _ (Or.inr ⟨t, ht, rfl⟩)

/-- Proposition 2.12 (2b): countable dependent product of countably-separated
spaces. -/
theorem countablySeparated_pi {ι : Type u} [Countable ι] (α : ι → Type v)
    [∀ i, MeasurableSpace (α i)] [hα : ∀ i, MeasurableSpace.CountablySeparated (α i)] :
    MeasurableSpace.CountablySeparated (∀ i : ι, α i) := by
  rw [MeasurableSpace.countablySeparated_def]
  have hsep : ∀ i, ∃ S : Set (Set (α i)), S.Countable ∧ (∀ s ∈ S, MeasurableSet s) ∧
      ∀ x y : α i, (∀ s ∈ S, x ∈ s ↔ y ∈ s) → x = y := fun i ↦ by
    rcases (MeasurableSpace.countablySeparated_def.mp (hα i)) with ⟨S, hSc, hSm, hS⟩
    exact ⟨S, hSc, hSm, fun x y h ↦ hS x trivial y trivial h⟩
  choose S hSc hSm hS using hsep
  refine ⟨⟨⋃ i : ι, (fun s : Set (α i) ↦ (fun f : ∀ j, α j ↦ f i) ⁻¹' s) '' S i,
    Set.countable_iUnion fun i ↦ (hSc i).image _, ?_, ?_⟩⟩
  · intro r hr
    rcases Set.mem_iUnion.mp hr with ⟨i, s, hs, rfl⟩
    exact measurable_pi_apply i (hSm i s hs)
  · intro f _ g _ hfg
    funext i
    exact hS i (f i) (g i) fun s hs ↦ hfg _ (Set.mem_iUnion.mpr ⟨i, s, hs, rfl⟩)

/-- Every countable type with the discrete σ-algebra `⊤` is countably separated. -/
theorem countablySeparated_top_of_countable (α : Type u) [Countable α] :
    @MeasurableSpace.CountablySeparated α ⊤ := by
  let _ : MeasurableSpace α := ⊤
  rw [MeasurableSpace.countablySeparated_def]
  refine ⟨⟨Set.range fun a : α ↦ ({a} : Set α), Set.countable_range _, fun _ _ ↦ trivial, ?_⟩⟩
  intro x _ y _ hxy
  exact ((hxy {x} ⟨x, rfl⟩).mp rfl).symm

/-- Every subsingleton measurable space is countably separated. -/
theorem countablySeparated_of_subsingleton (α : Type u) [Subsingleton α] [MeasurableSpace α] :
    MeasurableSpace.CountablySeparated α := by
  rw [MeasurableSpace.countablySeparated_def]
  exact ⟨⟨∅, Set.countable_empty, fun _ h ↦ False.elim h, fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Proposition 2.12 (3): singletons `{x}` are measurable in a
countably-separated space. -/
theorem measurableSet_singleton_of_countablySeparated {X : Type u}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] (x : X) :
    MeasurableSet ({x} : Set X) := by
  have : MeasurableSingletonClass X :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  exact MeasurableSet.singleton x

/-- Proposition 2.12 (4): the diagonal
`Set.diagonal X` is measurable in `X × X`. -/
theorem measurableSet_diagonal_of_countablySeparated (X : Type u)
    [MeasurableSpace X] [hX : MeasurableSpace.CountablySeparated X] :
    MeasurableSet (Set.diagonal X) := by
  rw [MeasurableSpace.countablySeparated_def] at hX
  rcases hX with ⟨S, hSc, hSm, hS⟩
  have hdiag : Set.diagonal X = ⋂ s ∈ S, (s ×ˢ s ∪ sᶜ ×ˢ sᶜ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_diagonal_iff, Set.mem_iInter, Set.mem_union, Set.mem_prod,
      Set.mem_compl_iff]
    refine ⟨fun h s _ ↦ ?_, fun h ↦ hS x trivial y trivial fun s hs ↦ ?_⟩
    · subst h
      by_cases hx : x ∈ s
      · exact Or.inl ⟨hx, hx⟩
      · exact Or.inr ⟨hx, hx⟩
    · rcases h s hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨fun _ ↦ hy, fun _ ↦ hx⟩
      · exact ⟨fun h' ↦ False.elim (hx h'), fun h' ↦ False.elim (hy h')⟩
  rw [hdiag]
  exact MeasurableSet.biInter hSc fun s hs ↦
    ((hSm s hs).prod (hSm s hs)).union ((hSm s hs).compl.prod (hSm s hs).compl)

/-- The equalizer `{a | f a = g a}` of two measurable maps into a countably-separated space is
measurable. -/
theorem measurableSet_eq_of_countablySeparated {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {f g : A → X} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : A | f a = g a} :=
  (hf.prodMk hg) (measurableSet_diagonal_of_countablySeparated X)

/-- Proposition 2.12 (5): the fixed-point set `{x | f x = x}` of a
measurable self-map is measurable. -/
theorem measurableSet_fixedPoints_of_countablySeparated {X : Type u}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {f : X → X} (hf : Measurable f) :
    MeasurableSet {x : X | f x = x} :=
  measurableSet_eq_of_countablySeparated hf measurable_id

/-- Lemma 4.30: for measurable `f : A × B → B` and `g : B → C` with `B`,
`C` countably separated, `{b | g b = c ∧ f (a, b) = b}` is measurable. -/
theorem measurableSet_readout_eq_and_update_fixed {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace.CountablySeparated B] [MeasurableSpace.CountablySeparated C]
    {f : A × B → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) (a : A) (c : C) :
    MeasurableSet {b : B | g b = c ∧ f (a, b) = b} :=
  (hg (measurableSet_singleton_of_countablySeparated c)).inter
    (measurableSet_fixedPoints_of_countablySeparated
      (hf.comp (measurable_const.prodMk measurable_id)))

/-! ### 2. Category `CSMeasCat` and Box Product Helpers (Definition 2.11) -/

/-- An object of the category `CSMeasCat` of countably-separated measurable spaces
(Definition 2.11). -/
structure CSMeasCat : Type (w + 1) where
  /-- The underlying carrier type. -/
  carrier : Type w
  /-- The σ-algebra on `carrier`. -/
  [meas : MeasurableSpace carrier]
  /-- Proof that `carrier` is countably separated. -/
  [countablySeparated : MeasurableSpace.CountablySeparated carrier]

instance CSMeasCat.instMeasurableSpace (A : CSMeasCat.{w}) : MeasurableSpace A.carrier :=
  A.meas

instance CSMeasCat.instCountablySeparated (A : CSMeasCat.{w}) :
    MeasurableSpace.CountablySeparated A.carrier :=
  A.countablySeparated

namespace CSMeasCat

/-- Package a countably-separated measurable space as an object of `CSMeasCat`. -/
@[expose] def of (α : Type w) [MeasurableSpace α] [MeasurableSpace.CountablySeparated α] :
    CSMeasCat.{w} := ⟨α⟩

/-- Package a countable type with discrete σ-algebra `⊤` as an object of `CSMeasCat`. -/
@[expose] def ofCountable (α : Type w) [Countable α] : CSMeasCat.{w} :=
  @CSMeasCat.mk α ⊤ (countablySeparated_top_of_countable α)

end CSMeasCat

/-- A morphism in `CSMeasCat` is a measurable function between countably-separated spaces. -/
@[ext]
structure CSMeasHom (A B : CSMeasCat.{w}) where
  /-- The underlying function. -/
  toFun : A.carrier → B.carrier
  /-- Proof that `toFun` is measurable. -/
  measurable_toFun : Measurable toFun

/-- Category structure on `CSMeasCat` (Definition 2.11). -/
instance instCategoryCSMeasCat : Category CSMeasCat.{w} where
  Hom := CSMeasHom
  id A := ⟨id, measurable_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.measurable_toFun.comp f.measurable_toFun⟩
  id_comp _ := by cases ‹_›; rfl
  comp_id _ := by cases ‹_›; rfl
  assoc _ _ _ := by rfl

/-- Evaluate a morphism `f : A ⟶ B` in `CSMeasCat`. -/
def CSMeasHom.apply {A B : CSMeasCat.{w}} (f : A ⟶ B) (a : A.carrier) : B.carrier := f.toFun a

/-- Function coercion for morphisms in `CSMeasCat`. -/
instance instCoeFunCSMeasHom (A B : CSMeasCat.{w}) :
    CoeFun (A ⟶ B) (fun _ ↦ A.carrier → B.carrier) where
  coe := CSMeasHom.apply

namespace CSMeasHom

@[simp] lemma id_apply (A : CSMeasCat.{w}) (a : A.carrier) : (𝟙 A : A ⟶ A) a = a := by rfl

@[simp] lemma comp_apply {A B C : CSMeasCat.{w}} (f : A ⟶ B) (g : B ⟶ C) (a : A.carrier) :
    (f ≫ g) a = g (f a) := by rfl

lemma measurable_apply {A B : CSMeasCat.{w}} (f : A ⟶ B) : Measurable (fun a ↦ f a) :=
  f.measurable_toFun

end CSMeasHom

/-- Forgetful map from `CSMeasCat` to `Type`. -/
abbrev csMeasCarrier : CSMeasCat.{w} → Type w := CSMeasCat.carrier

/-- Dependent product of input spaces of a `CSMeasCat`-box. -/
abbrev csMeasBoxIn (X : Box CSMeasCat.{w}) : Type w := (X.map csMeasCarrier).inVal

/-- Dependent product of output spaces of a `CSMeasCat`-box. -/
abbrev csMeasBoxOut (X : Box CSMeasCat.{w}) : Type w := (X.map csMeasCarrier).outVal

/-- Measurable space instance on each port of `P.map csMeasCarrier`. -/
instance instMeasurableSpaceCSMeasPort (P : TypedFinSet CSMeasCat.{w})
    (p : (P.map csMeasCarrier).ports) :
    MeasurableSpace ((P.map csMeasCarrier).typeOf p) :=
  (P.typeOf ((TypedFinSet.mapPortEquiv csMeasCarrier P).symm p)).meas

/-- Countable separation instance on each port of `P.map csMeasCarrier`. -/
instance instCountablySeparatedCSMeasPort (P : TypedFinSet CSMeasCat.{w})
    (p : (P.map csMeasCarrier).ports) :
    MeasurableSpace.CountablySeparated ((P.map csMeasCarrier).typeOf p) :=
  (P.typeOf ((TypedFinSet.mapPortEquiv csMeasCarrier P).symm p)).countablySeparated

/-- Proposition 2.12 (2c): `TypeProd (P.map csMeasCarrier)` is countably
separated. -/
instance instCountablySeparatedCSMeasTypeProd (P : TypedFinSet CSMeasCat.{w}) :
    MeasurableSpace.CountablySeparated (TypeProd (P.map csMeasCarrier)) :=
  countablySeparated_pi (fun p : (P.map csMeasCarrier).ports ↦ (P.map csMeasCarrier).typeOf p)

/-- The input product space `csMeasBoxIn X` is countably separated. -/
theorem countablySeparated_csMeasBoxIn (X : Box CSMeasCat.{w}) :
    MeasurableSpace.CountablySeparated (csMeasBoxIn X) :=
  instCountablySeparatedCSMeasTypeProd X.inp

/-- The output product space `csMeasBoxOut X` is countably separated. -/
theorem countablySeparated_csMeasBoxOut (X : Box CSMeasCat.{w}) :
    MeasurableSpace.CountablySeparated (csMeasBoxOut X) :=
  instCountablySeparatedCSMeasTypeProd X.outp

section CSMeasBoxEquivs

private lemma measurable_cast_csMeas {A B : CSMeasCat.{w}} (h : A = B) :
    Measurable (cast (congrArg csMeasCarrier h) : A.carrier → B.carrier) := by
  cases h
  exact measurable_id

private lemma measurable_csMeas_eval {P : TypedFinSet CSMeasCat.{w}} (p : P.ports) :
    Measurable fun x : TypeProd (P.map csMeasCarrier) ↦
      (x (TypedFinSet.mapPortEquiv csMeasCarrier P p) : (P.typeOf p).carrier) :=
  measurable_pi_apply (a := TypedFinSet.mapPortEquiv csMeasCarrier P p)

/-- Measurable equivalence `TypeProd ((P + Q).map csMeasCarrier) ≃ᵐ
TypeProd (P.map csMeasCarrier) × TypeProd (Q.map csMeasCarrier)`. -/
def csMeasTypeProdSumEquiv (P Q : TypedFinSet CSMeasCat.{w}) :
    TypeProd ((P.sum Q).map csMeasCarrier) ≃ᵐ
      TypeProd (P.map csMeasCarrier) × TypeProd (Q.map csMeasCarrier) where
  toFun x :=
    (fun p ↦ (x (TypedFinSet.mapPortEquiv csMeasCarrier (P.sum Q)
        (TypedFinSet.inlPort ((TypedFinSet.mapPortEquiv csMeasCarrier P).symm p))) :
        (P.map csMeasCarrier).typeOf p),
     fun q ↦ (x (TypedFinSet.mapPortEquiv csMeasCarrier (P.sum Q)
        (TypedFinSet.inrPort ((TypedFinSet.mapPortEquiv csMeasCarrier Q).symm q))) :
        (Q.map csMeasCarrier).typeOf q))
  invFun p := TypedFinSet.sumCases p.1 p.2
  left_inv _ := funext <| TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun p ↦
        measurable_csMeas_eval (P := P.sum Q)
          (TypedFinSet.inlPort ((TypedFinSet.mapPortEquiv csMeasCarrier P).symm p))
    · exact measurable_pi_iff.mpr fun q ↦
        measurable_csMeas_eval (P := P.sum Q)
          (TypedFinSet.inrPort ((TypedFinSet.mapPortEquiv csMeasCarrier Q).symm q))
  measurable_invFun :=
    Measurable.of_eval fun x ↦
      TypedFinSet.sumCases
        (motive := fun x' ↦ Measurable fun p :
            TypeProd (P.map csMeasCarrier) × TypeProd (Q.map csMeasCarrier) ↦
          ((TypedFinSet.sumCases p.1 p.2 : TypeProd ((P.sum Q).map csMeasCarrier))
            (TypedFinSet.mapPortEquiv csMeasCarrier (P.sum Q) x') :
            ((P.sum Q).typeOf x').carrier))
        (fun p ↦ (measurable_csMeas_eval p).comp measurable_fst)
        (fun q ↦ (measurable_csMeas_eval q).comp measurable_snd)
        ((TypedFinSet.mapPortEquiv csMeasCarrier (P.sum Q)).symm x)

/-- Measurable equivalence `csMeasBoxIn (X₁ ⊞ X₂) ≃ᵐ csMeasBoxIn X₁ × csMeasBoxIn X₂`. -/
def csMeasParInEquiv (X₁ X₂ : Box CSMeasCat.{w}) :
    csMeasBoxIn (X₁.par X₂) ≃ᵐ csMeasBoxIn X₁ × csMeasBoxIn X₂ :=
  csMeasTypeProdSumEquiv X₁.inp X₂.inp

/-- Measurable equivalence `csMeasBoxOut (X₁ ⊞ X₂) ≃ᵐ csMeasBoxOut X₁ × csMeasBoxOut X₂`. -/
def csMeasParOutEquiv (X₁ X₂ : Box CSMeasCat.{w}) :
    csMeasBoxOut (X₁.par X₂) ≃ᵐ csMeasBoxOut X₁ × csMeasBoxOut X₂ :=
  csMeasTypeProdSumEquiv X₁.outp X₂.outp

@[simp] lemma csMeasParInEquiv_apply_fst (X₁ X₂ : Box CSMeasCat.{w}) (x : csMeasBoxIn (X₁.par X₂)) :
    (csMeasParInEquiv X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) := by rfl

@[simp] lemma csMeasParInEquiv_apply_snd (X₁ X₂ : Box CSMeasCat.{w}) (x : csMeasBoxIn (X₁.par X₂)) :
    (csMeasParInEquiv X₁ X₂ x).2 = fun q ↦ x (TypedFinSet.inrPort q) := by rfl

@[simp] lemma csMeasParInEquiv_symm_inlPort (X₁ X₂ : Box CSMeasCat.{w})
    (x₁ : csMeasBoxIn X₁) (x₂ : csMeasBoxIn X₂) (p : X₁.inp.ports) :
    (csMeasParInEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inlPort p) = x₁ p := by rfl

@[simp] lemma csMeasParInEquiv_symm_inrPort (X₁ X₂ : Box CSMeasCat.{w})
    (x₁ : csMeasBoxIn X₁) (x₂ : csMeasBoxIn X₂) (q : X₂.inp.ports) :
    (csMeasParInEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inrPort q) = x₂ q := by rfl

@[simp] lemma csMeasParOutEquiv_apply_fst (X₁ X₂ : Box CSMeasCat.{w})
    (x : csMeasBoxOut (X₁.par X₂)) :
    (csMeasParOutEquiv X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) := by rfl

@[simp] lemma csMeasParOutEquiv_apply_snd (X₁ X₂ : Box CSMeasCat.{w})
    (x : csMeasBoxOut (X₁.par X₂)) :
    (csMeasParOutEquiv X₁ X₂ x).2 = fun q ↦ x (TypedFinSet.inrPort q) := by rfl

@[simp] lemma csMeasParOutEquiv_symm_inlPort (X₁ X₂ : Box CSMeasCat.{w})
    (x₁ : csMeasBoxOut X₁) (x₂ : csMeasBoxOut X₂) (p : X₁.outp.ports) :
    (csMeasParOutEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inlPort p) = x₁ p := by rfl

@[simp] lemma csMeasParOutEquiv_symm_inrPort (X₁ X₂ : Box CSMeasCat.{w})
    (x₁ : csMeasBoxOut X₁) (x₂ : csMeasBoxOut X₂) (q : X₂.outp.ports) :
    (csMeasParOutEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inrPort q) = x₂ q := by rfl

/-- Measurable equivalence `TypeProd ((TypedFinSet.empty CSMeasCat).map csMeasCarrier) ≃ᵐ PUnit`. -/
def csMeasEmptyEquiv :
    TypeProd ((TypedFinSet.empty CSMeasCat.{w}).map csMeasCarrier) ≃ᵐ PUnit.{w + 1} where
  toFun _ := PUnit.unit
  invFun _ e := Empty.elim e
  left_inv _ := funext fun e ↦ Empty.elim e
  right_inv _ := rfl
  measurable_toFun := measurable_const
  measurable_invFun := Measurable.of_eval fun e ↦ Empty.elim e

/-- Measurable equivalence `TypeProd ((TypedFinSet.ofSingle A).map csMeasCarrier) ≃ᵐ A.carrier`. -/
def csMeasSingleEquiv (A : CSMeasCat.{w}) :
    TypeProd ((TypedFinSet.ofSingle A).map csMeasCarrier) ≃ᵐ A.carrier where
  toFun x := x (TypedFinSet.singlePort A)
  invFun a _ := a
  left_inv x := funext fun p ↦ by rw [TypedFinSet.eq_singlePort A p]
  right_inv _ := rfl
  measurable_toFun :=
    measurable_csMeas_eval (P := TypedFinSet.ofSingle A) (TypedFinSet.singlePort A)
  measurable_invFun := Measurable.of_eval fun _ ↦ measurable_id

/-- Dependent-product input map of a `CSMeasCat`-wiring diagram `φ : X ⟶ Y`. -/
def csMeasVinp {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) :
    csMeasBoxIn Y × csMeasBoxOut X → csMeasBoxIn X :=
  vinp (WiringDiagram.map csMeasCarrier φ)

/-- Dependent-product output map of a `CSMeasCat`-wiring diagram `φ : X ⟶ Y`. -/
def csMeasVoutp {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) :
    csMeasBoxOut X → csMeasBoxOut Y :=
  voutp (WiringDiagram.map csMeasCarrier φ)

lemma csMeasVinp_def {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) :
    csMeasVinp φ = vinp (WiringDiagram.map csMeasCarrier φ) := by rfl

lemma csMeasVoutp_def {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) :
    csMeasVoutp φ = voutp (WiringDiagram.map csMeasCarrier φ) := by rfl

private lemma csMeasPort_cases {P Q : TypedFinSet CSMeasCat.{w}} (x : (P.sum Q).ports) :
    (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q) :=
  TypedFinSet.sumCases
    (motive := fun x ↦ (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q))
    (fun p ↦ Or.inl ⟨p, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) x

private lemma csMeasVinp_apply_inlPort {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y)
    (y : csMeasBoxIn Y) (x : csMeasBoxOut X) (p : X.inp.ports) {q : Y.inp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inlPort q)
    (ht : Y.inp.typeOf q = X.inp.typeOf p) :
    csMeasVinp φ (y, x) p = cast (congrArg csMeasCarrier ht) (y q) := by
  have hmap : WiringDiagram.inHom (WiringDiagram.map csMeasCarrier φ)
      (TypedFinSet.mapPortEquiv csMeasCarrier X.inp p) =
      TypedFinSet.inlPort (TypedFinSet.mapPortEquiv csMeasCarrier Y.inp q) := by
    simp [hq]
  exact vinp_apply_inlPort (WiringDiagram.map csMeasCarrier φ) y x
    (TypedFinSet.mapPortEquiv csMeasCarrier X.inp p) hmap (congrArg csMeasCarrier ht)

private lemma csMeasVinp_apply_inrPort {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y)
    (y : csMeasBoxIn Y) (x : csMeasBoxOut X) (p : X.inp.ports) {q : X.outp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inrPort q)
    (ht : X.outp.typeOf q = X.inp.typeOf p) :
    csMeasVinp φ (y, x) p = cast (congrArg csMeasCarrier ht) (x q) := by
  have hmap : WiringDiagram.inHom (WiringDiagram.map csMeasCarrier φ)
      (TypedFinSet.mapPortEquiv csMeasCarrier X.inp p) =
      TypedFinSet.inrPort (TypedFinSet.mapPortEquiv csMeasCarrier X.outp q) := by
    simp [hq]
  exact vinp_apply_inrPort (WiringDiagram.map csMeasCarrier φ) y x
    (TypedFinSet.mapPortEquiv csMeasCarrier X.inp p) hmap (congrArg csMeasCarrier ht)

private lemma csMeasVoutp_apply_of_eq {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y)
    (x : csMeasBoxOut X) (p : Y.outp.ports) {q : X.outp.ports}
    (hq : WiringDiagram.outHom φ p = q) (ht : X.outp.typeOf q = Y.outp.typeOf p) :
    csMeasVoutp φ x p = cast (congrArg csMeasCarrier ht) (x q) := by
  have hmap : WiringDiagram.outHom (WiringDiagram.map csMeasCarrier φ)
      (TypedFinSet.mapPortEquiv csMeasCarrier Y.outp p) =
      TypedFinSet.mapPortEquiv csMeasCarrier X.outp q := by
    simp [hq]
  exact voutp_apply_of_eq (WiringDiagram.map csMeasCarrier φ) x
    (TypedFinSet.mapPortEquiv csMeasCarrier Y.outp p) hmap (congrArg csMeasCarrier ht)

/-- Output evaluation `csMeasVoutp φ` of any `CSMeasCat`-wiring diagram is measurable. -/
theorem measurable_csMeasVoutp {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) :
    Measurable (csMeasVoutp φ) := by
  refine Measurable.of_eval fun q ↦ ?_
  have hfun : (fun x : csMeasBoxOut X ↦ csMeasVoutp φ x q) =
      fun x ↦ cast (congrArg csMeasCarrier ((WiringDiagram.outHom φ).type_eq_apply q))
        (x (WiringDiagram.outHom φ q)) :=
    funext fun x ↦ csMeasVoutp_apply_of_eq φ x q rfl ((WiringDiagram.outHom φ).type_eq_apply q)
  rw [hfun]
  exact (measurable_cast_csMeas ((WiringDiagram.outHom φ).type_eq_apply q)).comp
    (measurable_csMeas_eval (WiringDiagram.outHom φ q))

/-- Input evaluation `csMeasVinp φ` of any `CSMeasCat`-wiring diagram is measurable. -/
theorem measurable_csMeasVinp {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) :
    Measurable (csMeasVinp φ) := by
  refine Measurable.of_eval fun p ↦ ?_
  rcases csMeasPort_cases (WiringDiagram.inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have ht : Y.inp.typeOf q = X.inp.typeOf p := by
      have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
    have hfun : (fun z : csMeasBoxIn Y × csMeasBoxOut X ↦ csMeasVinp φ z p) =
        fun z ↦ cast (congrArg csMeasCarrier ht) (z.1 q) :=
      funext fun ⟨y, x⟩ ↦ csMeasVinp_apply_inlPort φ y x p hq ht
    rw [hfun]
    exact (measurable_cast_csMeas ht).comp ((measurable_csMeas_eval q).comp measurable_fst)
  · have ht : X.outp.typeOf q = X.inp.typeOf p := by
      have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
    have hfun : (fun z : csMeasBoxIn Y × csMeasBoxOut X ↦ csMeasVinp φ z p) =
        fun z ↦ cast (congrArg csMeasCarrier ht) (z.2 q) :=
      funext fun ⟨y, x⟩ ↦ csMeasVinp_apply_inrPort φ y x p hq ht
    rw [hfun]
    exact (measurable_cast_csMeas ht).comp ((measurable_csMeas_eval q).comp measurable_snd)

@[simp]
lemma csMeasVinp_id (X : Box CSMeasCat.{w}) (p : csMeasBoxIn X × csMeasBoxOut X) :
    csMeasVinp (𝟙 X) p = p.1 := by
  dsimp only [csMeasVinp]
  rw [show WiringDiagram.map csMeasCarrier (𝟙 X) = 𝟙 (X.map csMeasCarrier) from
    (Box.mapFunctor csMeasCarrier).map_id X, vinp_id]

@[simp]
lemma csMeasVoutp_id (X : Box CSMeasCat.{w}) (x : csMeasBoxOut X) :
    csMeasVoutp (𝟙 X) x = x := by
  dsimp only [csMeasVoutp]
  rw [show WiringDiagram.map csMeasCarrier (𝟙 X) = 𝟙 (X.map csMeasCarrier) from
    (Box.mapFunctor csMeasCarrier).map_id X, voutp_id]

@[simp]
lemma csMeasVoutp_comp {X Y Z : Box CSMeasCat.{w}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (x : csMeasBoxOut X) :
    csMeasVoutp (φ ≫ ψ) x = csMeasVoutp ψ (csMeasVoutp φ x) := by
  dsimp only [csMeasVoutp]
  rw [show WiringDiagram.map csMeasCarrier (φ ≫ ψ) =
    WiringDiagram.map csMeasCarrier φ ≫ WiringDiagram.map csMeasCarrier ψ from
    (Box.mapFunctor csMeasCarrier).map_comp φ ψ, voutp_comp]

@[simp]
lemma csMeasVinp_comp {X Y Z : Box CSMeasCat.{w}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (z : csMeasBoxIn Z) (x : csMeasBoxOut X) :
    csMeasVinp (φ ≫ ψ) (z, x) = csMeasVinp φ (csMeasVinp ψ (z, csMeasVoutp φ x), x) := by
  dsimp only [csMeasVinp, csMeasVoutp]
  rw [show WiringDiagram.map csMeasCarrier (φ ≫ ψ) =
    WiringDiagram.map csMeasCarrier φ ≫ WiringDiagram.map csMeasCarrier ψ from
    (Box.mapFunctor csMeasCarrier).map_comp φ ψ, vinp_comp]

@[simp]
lemma csMeasVinp_par {X₁ Y₁ X₂ Y₂ : Box CSMeasCat.{w}} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (y₁ : csMeasBoxIn Y₁) (y₂ : csMeasBoxIn Y₂)
    (x₁ : csMeasBoxOut X₁) (x₂ : csMeasBoxOut X₂) :
    csMeasParInEquiv X₁ X₂ (csMeasVinp (WiringDiagram.par φ₁ φ₂)
      ((csMeasParInEquiv Y₁ Y₂).symm (y₁, y₂), (csMeasParOutEquiv X₁ X₂).symm (x₁, x₂))) =
      (csMeasVinp φ₁ (y₁, x₁), csMeasVinp φ₂ (y₂, x₂)) := by
  refine Prod.ext (funext fun (p : X₁.inp.ports) ↦ ?_) (funext fun (p : X₂.inp.ports) ↦ ?_)
  · rw [csMeasParInEquiv_apply_fst]
    rcases csMeasPort_cases (WiringDiagram.inHom φ₁ p) with ⟨y, h⟩ | ⟨x', h⟩
    · have hy : Y₁.inp.typeOf y = X₁.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₁).type_eq_apply p; rw [h] at ht; exact ht
      have h1 := csMeasVinp_apply_inlPort (WiringDiagram.par φ₁ φ₂)
        ((csMeasParInEquiv Y₁ Y₂).symm (y₁, y₂)) ((csMeasParOutEquiv X₁ X₂).symm (x₁, x₂))
        (TypedFinSet.inlPort p) (q := TypedFinSet.inlPort y) (by simp [h]) hy
      rw [csMeasParInEquiv_symm_inlPort] at h1
      exact h1.trans (csMeasVinp_apply_inlPort φ₁ y₁ x₁ p h hy).symm
    · have hx' : X₁.outp.typeOf x' = X₁.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₁).type_eq_apply p; rw [h] at ht; exact ht
      have h1 := csMeasVinp_apply_inrPort (WiringDiagram.par φ₁ φ₂)
        ((csMeasParInEquiv Y₁ Y₂).symm (y₁, y₂)) ((csMeasParOutEquiv X₁ X₂).symm (x₁, x₂))
        (TypedFinSet.inlPort p) (q := TypedFinSet.inlPort x') (by simp [h]) hx'
      rw [csMeasParOutEquiv_symm_inlPort] at h1
      exact h1.trans (csMeasVinp_apply_inrPort φ₁ y₁ x₁ p h hx').symm
  · rw [csMeasParInEquiv_apply_snd]
    rcases csMeasPort_cases (WiringDiagram.inHom φ₂ p) with ⟨y, h⟩ | ⟨x', h⟩
    · have hy : Y₂.inp.typeOf y = X₂.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₂).type_eq_apply p; rw [h] at ht; exact ht
      have h1 := csMeasVinp_apply_inlPort (WiringDiagram.par φ₁ φ₂)
        ((csMeasParInEquiv Y₁ Y₂).symm (y₁, y₂)) ((csMeasParOutEquiv X₁ X₂).symm (x₁, x₂))
        (TypedFinSet.inrPort p) (q := TypedFinSet.inrPort y) (by simp [h]) hy
      rw [csMeasParInEquiv_symm_inrPort] at h1
      exact h1.trans (csMeasVinp_apply_inlPort φ₂ y₂ x₂ p h hy).symm
    · have hx' : X₂.outp.typeOf x' = X₂.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₂).type_eq_apply p; rw [h] at ht; exact ht
      have h1 := csMeasVinp_apply_inrPort (WiringDiagram.par φ₁ φ₂)
        ((csMeasParInEquiv Y₁ Y₂).symm (y₁, y₂)) ((csMeasParOutEquiv X₁ X₂).symm (x₁, x₂))
        (TypedFinSet.inrPort p) (q := TypedFinSet.inrPort x') (by simp [h]) hx'
      rw [csMeasParOutEquiv_symm_inrPort] at h1
      exact h1.trans (csMeasVinp_apply_inrPort φ₂ y₂ x₂ p h hx').symm

@[simp]
lemma csMeasVoutp_par {X₁ Y₁ X₂ Y₂ : Box CSMeasCat.{w}} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (x₁ : csMeasBoxOut X₁) (x₂ : csMeasBoxOut X₂) :
    csMeasParOutEquiv Y₁ Y₂ (csMeasVoutp (WiringDiagram.par φ₁ φ₂)
      ((csMeasParOutEquiv X₁ X₂).symm (x₁, x₂))) =
      (csMeasVoutp φ₁ x₁, csMeasVoutp φ₂ x₂) := by
  refine Prod.ext (funext fun (q : Y₁.outp.ports) ↦ ?_) (funext fun (q : Y₂.outp.ports) ↦ ?_)
  · rw [csMeasParOutEquiv_apply_fst]
    have h1 := csMeasVoutp_apply_of_eq (WiringDiagram.par φ₁ φ₂)
      ((csMeasParOutEquiv X₁ X₂).symm (x₁, x₂)) (TypedFinSet.inlPort q)
      (q := TypedFinSet.inlPort (WiringDiagram.outHom φ₁ q)) (by simp)
      ((WiringDiagram.outHom φ₁).type_eq_apply q)
    rw [csMeasParOutEquiv_symm_inlPort] at h1
    exact h1.trans (csMeasVoutp_apply_of_eq φ₁ x₁ q rfl
      ((WiringDiagram.outHom φ₁).type_eq_apply q)).symm
  · rw [csMeasParOutEquiv_apply_snd]
    have h1 := csMeasVoutp_apply_of_eq (WiringDiagram.par φ₁ φ₂)
      ((csMeasParOutEquiv X₁ X₂).symm (x₁, x₂)) (TypedFinSet.inrPort q)
      (q := TypedFinSet.inrPort (WiringDiagram.outHom φ₂ q)) (by simp)
      ((WiringDiagram.outHom φ₂).type_eq_apply q)
    rw [csMeasParOutEquiv_symm_inrPort] at h1
    exact h1.trans (csMeasVoutp_apply_of_eq φ₂ x₂ q rfl
      ((WiringDiagram.outHom φ₂).type_eq_apply q)).symm

end CSMeasBoxEquivs

/-! ### 3. Open Measurable Dynamical Systems (Definitions 2.13, 4.2) -/

/-- An open measurable dynamical system `(S, μ, readout, update)` inhabiting a `CSMeasCat`-box `X`
(Definitions 2.13, 4.2).

We include `[MeasureTheory.SFinite measure]` so that `Measure.prod` in parallel composition
(Remark 4.7) is well-defined, associative (`Measure.prodAssoc_prod`), symmetric
(`Measure.prod_swap`), and unital with respect to `Measure.dirac PUnit.unit`
(`Measure.dirac_prod`, `Measure.prod_dirac`). -/
structure MeasurableSystem (X : Box CSMeasCat.{w}) where
  /-- The state space `S`. -/
  State : Type w
  /-- The σ-algebra on `State`. -/
  [meas : MeasurableSpace State]
  /-- Witness that `State` is countably separated. -/
  [countablySeparated : MeasurableSpace.CountablySeparated State]
  /-- The measure `μ` on `State`. -/
  measure : Measure State
  /-- S-finiteness of `measure`, needed for associative/symmetric product measures. -/
  [sFinite : SFinite measure]
  /-- The measurable readout map `S → csMeasBoxOut X`. -/
  readout : State → csMeasBoxOut X
  /-- Proof that `readout` is measurable. -/
  measurable_readout : Measurable readout
  /-- The measurable update map `csMeasBoxIn X × S → S`. -/
  update : csMeasBoxIn X × State → State
  /-- Proof that `update` is measurable. -/
  measurable_update : Measurable update

instance MeasurableSystem.instMeasurableSpace {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) :
    MeasurableSpace F.State :=
  F.meas

instance MeasurableSystem.instCountablySeparated {X : Box CSMeasCat.{w}}
    (F : MeasurableSystem X) : MeasurableSpace.CountablySeparated F.State :=
  F.countablySeparated

instance MeasurableSystem.instSFinite {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) :
    SFinite F.measure :=
  F.sFinite

namespace MeasurableSystem

private lemma mk_eq_mk {X : Box CSMeasCat.{w}} {S : Type w}
    {m : MeasurableSpace S} {cs : MeasurableSpace.CountablySeparated S}
    {μ : Measure S} {sf : SFinite μ}
    {r₁ r₂ : S → csMeasBoxOut X} {hr₁ : Measurable r₁} {hr₂ : Measurable r₂}
    {u₁ u₂ : csMeasBoxIn X × S → S} {hu₁ : Measurable u₁} {hu₂ : Measurable u₂}
    (hr : r₁ = r₂) (hu : u₁ = u₂) :
    @MeasurableSystem.mk X S m cs μ sf r₁ hr₁ u₁ hu₁ =
      @MeasurableSystem.mk X S m cs μ sf r₂ hr₂ u₂ hu₂ := by
  subst hr; subst hu; rfl

/-- Construct a measurable system on the single-port box `Box.ofSingle A B`
(Definition 2.13). -/
@[expose] def ofSingle {A B : CSMeasCat.{w}} (S : Type w)
    [MeasurableSpace S] [MeasurableSpace.CountablySeparated S]
    (μ : Measure S) [SFinite μ]
    (rdt : S → B.carrier) (hrdt : Measurable rdt)
    (upd : A.carrier × S → S) (hupd : Measurable upd) :
    MeasurableSystem (Box.ofSingle A B) where
  State := S
  measure := μ
  readout s := (csMeasSingleEquiv B).symm (rdt s)
  measurable_readout := (csMeasSingleEquiv B).symm.measurable.comp hrdt
  update p := upd (csMeasSingleEquiv A p.1, p.2)
  measurable_update :=
    hupd.comp (((csMeasSingleEquiv A).measurable.comp measurable_fst).prodMk measurable_snd)

/-! ### 4. Steady States, Steady-State Measure, and Countable Discrete Remark -/

/-- The set of `(a, b)`-steady states of a measurable system `F`. -/
def steadyStateSet {X : Box CSMeasCat.{w}} (F : MeasurableSystem X)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) : Set F.State :=
  {s | F.readout s = b ∧ F.update (a, s) = s}

@[simp]
lemma mem_steadyStateSet {X : Box CSMeasCat.{w}} (F : MeasurableSystem X)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) (s : F.State) :
    s ∈ F.steadyStateSet a b ↔ F.readout s = b ∧ F.update (a, s) = s := by rfl

/-- By Lemma 4.30, the `(a, b)`-steady-state set of a measurable system is measurable. -/
theorem measurableSet_steadyStateSet {X : Box CSMeasCat.{w}} (F : MeasurableSystem X)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) :
    MeasurableSet (F.steadyStateSet a b) :=
  measurableSet_readout_eq_and_update_fixed F.measurable_update F.measurable_readout a b

/-- The steady-state measure `M_{a,b} = μ(steadyStateSet a b) ∈ ENNReal`
(`DS--Invariant.tex:2259-2268`). -/
noncomputable def steadyStateMeasure {X : Box CSMeasCat.{w}} (F : MeasurableSystem X)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) : ENNReal :=
  F.measure (F.steadyStateSet a b)

lemma steadyStateMeasure_def {X : Box CSMeasCat.{w}} (F : MeasurableSystem X)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) :
    F.steadyStateMeasure a b = F.measure (F.steadyStateSet a b) := by rfl

/-- Lift a `Type`-box with countable port types to a `CSMeasCat`-box with discrete σ-algebra `⊤`. -/
@[expose] def boxOfCountable (X : Box (Type w))
    (hIn : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOut : ∀ q : X.outp.ports, Countable (X.outp.typeOf q)) :
    Box CSMeasCat.{w} where
  inp := ⟨X.inp.ports, fun p ↦ @CSMeasCat.ofCountable (X.inp.typeOf p) (hIn p)⟩
  outp := ⟨X.outp.ports, fun q ↦ @CSMeasCat.ofCountable (X.outp.typeOf q) (hOut q)⟩

/-- Remark 2.14 (`DS--Invariant.tex:706-710`): a countable discrete topological space is Hausdorff,
second-countable, and its Borel σ-algebra is `⊤`. -/
theorem discreteTopology_countable_borel (α : Type w) [Countable α] :
    @T2Space α ⊥ ∧ @SecondCountableTopology α ⊥ ∧ @BorelSpace α ⊥ ⊤ := by
  let _ : TopologicalSpace α := ⊥
  let _ : MeasurableSpace α := ⊤
  have : DiscreteTopology α := ⟨rfl⟩
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact ⟨le_antisymm
    (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩

/-! ### 5. Unit, Parallel Composition, and Wiring (Remark 4.7) -/

private lemma closed_outVal_eq (x y : csMeasBoxOut (Box.closed CSMeasCat.{w})) : x = y :=
  funext fun e ↦ Empty.elim e

/-- Trivial measurable system on the closed box `□`, with state space `PUnit` and Dirac measure
(Remark 4.7). -/
@[expose] noncomputable def unit : MeasurableSystem (Box.closed CSMeasCat.{w}) where
  State := PUnit.{w + 1}
  countablySeparated := countablySeparated_of_subsingleton PUnit.{w + 1}
  measure := Measure.dirac PUnit.unit
  readout _ := csMeasEmptyEquiv.symm PUnit.unit
  measurable_readout := measurable_const
  update _ := PUnit.unit
  measurable_update := measurable_const

@[simp] lemma unit_readout (s : PUnit.{w + 1}) :
    (unit.{w}).readout s = csMeasEmptyEquiv.symm PUnit.unit := by rfl

@[simp] lemma unit_update (p : csMeasBoxIn (Box.closed CSMeasCat.{w}) × PUnit.{w + 1}) :
    (unit.{w}).update p = PUnit.unit := by rfl

@[simp] lemma unit_measure : (unit.{w}).measure = Measure.dirac PUnit.unit := by rfl

/-- Parallel composition `F₁ ⊠ F₂` of measurable systems using `Measure.prod`
(Remark 4.7). -/
@[expose] noncomputable def par {X₁ X₂ : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂) :
    MeasurableSystem (X₁.par X₂) where
  State := F₁.State × F₂.State
  countablySeparated := countablySeparated_prod F₁.State F₂.State
  measure := F₁.measure.prod F₂.measure
  readout s := (csMeasParOutEquiv X₁ X₂).symm (F₁.readout s.1, F₂.readout s.2)
  measurable_readout :=
    (csMeasParOutEquiv X₁ X₂).symm.measurable.comp
      ((F₁.measurable_readout.comp measurable_fst).prodMk
        (F₂.measurable_readout.comp measurable_snd))
  update p :=
    let a := csMeasParInEquiv X₁ X₂ p.1
    (F₁.update (a.1, p.2.1), F₂.update (a.2, p.2.2))
  measurable_update := by
    have ha : Measurable fun p : csMeasBoxIn (X₁.par X₂) × (F₁.State × F₂.State) ↦
        csMeasParInEquiv X₁ X₂ p.1 :=
      (csMeasParInEquiv X₁ X₂).measurable.comp measurable_fst
    exact (F₁.measurable_update.comp
      ((measurable_fst.comp ha).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (F₂.measurable_update.comp
        ((measurable_snd.comp ha).prodMk (measurable_snd.comp measurable_snd)))

@[simp] lemma par_measure {X₁ X₂ : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂) :
    (F₁.par F₂).measure = F₁.measure.prod F₂.measure := by rfl

@[simp] lemma par_readout {X₁ X₂ : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂) (s : F₁.State × F₂.State) :
    (F₁.par F₂).readout s = (csMeasParOutEquiv X₁ X₂).symm (F₁.readout s.1, F₂.readout s.2) := by
  rfl

@[simp] lemma par_update {X₁ X₂ : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂)
    (p : csMeasBoxIn (X₁.par X₂) × (F₁.State × F₂.State)) :
    (F₁.par F₂).update p =
      (F₁.update ((csMeasParInEquiv X₁ X₂ p.1).1, p.2.1),
        F₂.update ((csMeasParInEquiv X₁ X₂ p.1).2, p.2.2)) := by rfl

/-- Wiring application `MS(φ)(F)` of `φ : X ⟶ Y` to `F : MeasurableSystem X`
(Definition 4.13, Eq. (19)). -/
@[expose] def wire {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) (F : MeasurableSystem X) :
    MeasurableSystem Y where
  State := F.State
  meas := F.meas
  countablySeparated := F.countablySeparated
  measure := F.measure
  sFinite := F.sFinite
  readout s := csMeasVoutp φ (F.readout s)
  measurable_readout := (measurable_csMeasVoutp φ).comp F.measurable_readout
  update p := F.update (csMeasVinp φ (p.1, F.readout p.2), p.2)
  measurable_update :=
    F.measurable_update.comp
      (((measurable_csMeasVinp φ).comp
        (measurable_fst.prodMk (F.measurable_readout.comp measurable_snd))).prodMk measurable_snd)

@[simp] lemma wire_measure {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) (F : MeasurableSystem X) :
    (F.wire φ).measure = F.measure := by rfl

@[simp] lemma wire_readout {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) (F : MeasurableSystem X)
    (s : F.State) : (F.wire φ).readout s = csMeasVoutp φ (F.readout s) := by rfl

@[simp] lemma wire_update {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) (F : MeasurableSystem X)
    (p : csMeasBoxIn Y × F.State) :
    (F.wire φ).update p = F.update (csMeasVinp φ (p.1, F.readout p.2), p.2) := by rfl

/-- Strict identity law for wiring measurable systems: `F.wire (𝟙 X) = F`. -/
@[simp]
theorem wire_id {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) : F.wire (𝟙 X) = F := by
  cases F with
  | mk S μ rdt hrdt upd hupd =>
    refine mk_eq_mk (funext fun s ↦ by simp) (funext fun ⟨a, s⟩ ↦ by simp)

/-- Strict composition law for wiring measurable systems:
`(F.wire φ).wire ψ = F.wire (φ ≫ ψ)` (Theorem 4.14). -/
theorem wire_comp {X Y Z : Box CSMeasCat.{w}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (F : MeasurableSystem X) :
    (F.wire φ).wire ψ = F.wire (φ ≫ ψ) := by
  dsimp only [wire]
  exact mk_eq_mk (funext fun s ↦ by simp) (funext fun ⟨z, s⟩ ↦ by simp)

/-- Strict parallel compatibility for wiring measurable systems
(Theorem 4.14). -/
theorem wire_par {X₁ Y₁ X₂ Y₂ : Box CSMeasCat.{w}} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂) :
    (F₁.par F₂).wire (WiringDiagram.par φ₁ φ₂) = (F₁.wire φ₁).par (F₂.wire φ₂) := by
  dsimp only [wire, par]
  refine mk_eq_mk ?_ ?_
  · funext ⟨s₁, s₂⟩
    exact (csMeasParOutEquiv Y₁ Y₂).injective (by simp)
  · funext ⟨y, s₁, s₂⟩
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (csMeasParInEquiv Y₁ Y₂).symm.surjective y
    simp only [csMeasVinp_par, MeasurableEquiv.apply_symm_apply]

/-! ### 6. Isomorphisms and Coherence (Theorem 4.14) -/

/-- An isomorphism between measurable systems on `X` is a measure-preserving measurable equivalence
of state spaces commuting with readout and update. -/
structure Iso {X : Box CSMeasCat.{w}} (F₁ F₂ : MeasurableSystem X) where
  /-- Measurable equivalence between state spaces. -/
  equiv : F₁.State ≃ᵐ F₂.State
  /-- Measure preservation: pushforward of `F₁.measure` equals `F₂.measure`. -/
  map_measure : Measure.map equiv F₁.measure = F₂.measure
  /-- Compatibility with readout functions. -/
  readout_eq : ∀ s, F₂.readout (equiv s) = F₁.readout s
  /-- Compatibility with update functions. -/
  update_eq : ∀ a s, F₂.update (a, equiv s) = equiv (F₁.update (a, s))

namespace Iso

/-- Identity isomorphism of a measurable system. -/
def refl {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) : Iso F F where
  equiv := MeasurableEquiv.refl F.State
  map_measure := Measure.map_id
  readout_eq _ := rfl
  update_eq _ _ := rfl

/-- Inverse of a measurable system isomorphism. -/
def symm {X : Box CSMeasCat.{w}} {F₁ F₂ : MeasurableSystem X} (e : Iso F₁ F₂) : Iso F₂ F₁ where
  equiv := e.equiv.symm
  map_measure := by
    rw [← e.map_measure, Measure.map_map e.equiv.symm.measurable e.equiv.measurable]
    have hcomp : (e.equiv.symm ∘ e.equiv : F₁.State → F₁.State) = id :=
      funext e.equiv.symm_apply_apply
    rw [hcomp, Measure.map_id]
  readout_eq s := by rw [← e.readout_eq (e.equiv.symm s), e.equiv.apply_symm_apply]
  update_eq a s := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply, ← e.update_eq, e.equiv.apply_symm_apply]

/-- Composition of measurable system isomorphisms. -/
def trans {X : Box CSMeasCat.{w}} {F₁ F₂ F₃ : MeasurableSystem X}
    (e₁ : Iso F₁ F₂) (e₂ : Iso F₂ F₃) : Iso F₁ F₃ where
  equiv := e₁.equiv.trans e₂.equiv
  map_measure := by
    change Measure.map (e₂.equiv ∘ e₁.equiv) F₁.measure = F₃.measure
    rw [← Measure.map_map e₂.equiv.measurable e₁.equiv.measurable, e₁.map_measure, e₂.map_measure]
  readout_eq s := by simp [e₂.readout_eq, e₁.readout_eq]
  update_eq a s := by simp [e₂.update_eq, e₁.update_eq]

/-- Isomorphism induced by wiring both sides along `φ : X ⟶ Y`. -/
def wire {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) {F₁ F₂ : MeasurableSystem X}
    (e : Iso F₁ F₂) : Iso (F₁.wire φ) (F₂.wire φ) where
  equiv := e.equiv
  map_measure := e.map_measure
  readout_eq (s : F₁.State) := congrArg (csMeasVoutp φ) (e.readout_eq s)
  update_eq y (s : F₁.State) := by
    change F₂.update (csMeasVinp φ (y, F₂.readout (e.equiv s)), e.equiv s) =
      e.equiv (F₁.update (csMeasVinp φ (y, F₁.readout s), s))
    rw [e.readout_eq s, e.update_eq]

/-- Isomorphism induced by parallel composition of two measurable system isomorphisms. -/
def par {X₁ X₂ : Box CSMeasCat.{w}} {F₁ G₁ : MeasurableSystem X₁} {F₂ G₂ : MeasurableSystem X₂}
    (e₁ : Iso F₁ G₁) (e₂ : Iso F₂ G₂) : Iso (F₁.par F₂) (G₁.par G₂) where
  equiv := e₁.equiv.prodCongr e₂.equiv
  map_measure := by
    change Measure.map (Prod.map e₁.equiv e₂.equiv) (F₁.measure.prod F₂.measure) =
      G₁.measure.prod G₂.measure
    rw [← Measure.map_prod_map F₁.measure F₂.measure e₁.equiv.measurable e₂.equiv.measurable,
      e₁.map_measure, e₂.map_measure]
  readout_eq s := by
    change (csMeasParOutEquiv X₁ X₂).symm (G₁.readout (e₁.equiv s.1), G₂.readout (e₂.equiv s.2)) =
      (csMeasParOutEquiv X₁ X₂).symm (F₁.readout s.1, F₂.readout s.2)
    rw [e₁.readout_eq, e₂.readout_eq]
  update_eq a s := by
    change (G₁.update ((csMeasParInEquiv X₁ X₂ a).1, e₁.equiv s.1),
        G₂.update ((csMeasParInEquiv X₁ X₂ a).2, e₂.equiv s.2)) =
      (e₁.equiv (F₁.update ((csMeasParInEquiv X₁ X₂ a).1, s.1)),
        e₂.equiv (F₂.update ((csMeasParInEquiv X₁ X₂ a).2, s.2)))
    rw [e₁.update_eq, e₂.update_eq]

/-- Isomorphic measurable systems have equal steady-state measures. -/
theorem steadyStateMeasure_eq {X : Box CSMeasCat.{w}} {F₁ F₂ : MeasurableSystem X} (e : Iso F₁ F₂)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) :
    F₁.steadyStateMeasure a b = F₂.steadyStateMeasure a b := by
  rw [steadyStateMeasure_def, steadyStateMeasure_def, ← e.map_measure,
    Measure.map_apply e.equiv.measurable (F₂.measurableSet_steadyStateSet a b)]
  congr 1
  ext s
  simp only [Set.mem_preimage, mem_steadyStateSet, e.readout_eq, e.update_eq,
    EmbeddingLike.apply_eq_iff_eq]

end Iso

/-- Isomorphic measurable systems have equal steady-state measures. -/
theorem steadyStateMeasure_eq_of_iso {X : Box CSMeasCat.{w}} {F₁ F₂ : MeasurableSystem X}
    (e : Iso F₁ F₂) (a : csMeasBoxIn X) (b : csMeasBoxOut X) :
    F₁.steadyStateMeasure a b = F₂.steadyStateMeasure a b :=
  e.steadyStateMeasure_eq a b

private def punitProdMeasurableEquiv (α : Type w) [MeasurableSpace α] :
    PUnit.{w + 1} × α ≃ᵐ α where
  toEquiv := Equiv.punitProd α
  measurable_toFun := measurable_snd
  measurable_invFun := measurable_const.prodMk measurable_id

private def prodPUnitMeasurableEquiv (α : Type w) [MeasurableSpace α] :
    α × PUnit.{w + 1} ≃ᵐ α where
  toEquiv := Equiv.prodPUnit α
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk measurable_const

/-- Associativity isomorphism `((F₁ ⊠ F₂) ⊠ F₃).wire (α_ X Y Z).hom ≅ F₁ ⊠ (F₂ ⊠ F₃)`. -/
def isoParAssoc {X Y Z : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X) (F₂ : MeasurableSystem Y) (F₃ : MeasurableSystem Z) :
    Iso (((F₁.par F₂).par F₃).wire (α_ X Y Z).hom) (F₁.par (F₂.par F₃)) where
  equiv := MeasurableEquiv.prodAssoc
  map_measure := by
    rw [wire_measure, par_measure, par_measure, par_measure, par_measure]
    exact Measure.prodAssoc_prod
  readout_eq s := by
    rcases s with ⟨⟨s₁, s₂⟩, s₃⟩
    dsimp only [wire, par]
    funext (p : (X.par (Y.par Z)).outp.ports)
    rcases csMeasPort_cases p with ⟨p, rfl⟩ | ⟨yz, rfl⟩
    · rw [csMeasVoutp_apply_of_eq (α_ X Y Z).hom _ (TypedFinSet.inlPort p)
        (q := TypedFinSet.inlPort (TypedFinSet.inlPort p)) (by simp) rfl]
      rfl
    · rcases csMeasPort_cases yz with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [csMeasVoutp_apply_of_eq (α_ X Y Z).hom _
          (TypedFinSet.inrPort (TypedFinSet.inlPort p))
          (q := TypedFinSet.inlPort (TypedFinSet.inrPort p)) (by simp) rfl]
        rfl
      · rw [csMeasVoutp_apply_of_eq (α_ X Y Z).hom _
          (TypedFinSet.inrPort (TypedFinSet.inrPort p))
          (q := TypedFinSet.inrPort p) (by simp) rfl]
        rfl
  update_eq a s := by
    rcases s with ⟨⟨s₁, s₂⟩, s₃⟩
    dsimp only [wire, par]
    obtain ⟨⟨ax, ayz⟩, rfl⟩ := (csMeasParInEquiv X (Y.par Z)).symm.surjective a
    obtain ⟨⟨ay, az⟩, rfl⟩ := (csMeasParInEquiv Y Z).symm.surjective ayz
    have hvin : csMeasVinp (α_ X Y Z).hom
        ((csMeasParInEquiv X (Y.par Z)).symm (ax, (csMeasParInEquiv Y Z).symm (ay, az)),
          (csMeasParOutEquiv (X.par Y) Z).symm
            ((csMeasParOutEquiv X Y).symm (F₁.readout s₁, F₂.readout s₂), F₃.readout s₃)) =
        (csMeasParInEquiv (X.par Y) Z).symm ((csMeasParInEquiv X Y).symm (ax, ay), az) := by
      funext (p : ((X.par Y).par Z).inp.ports)
      rcases csMeasPort_cases p with ⟨xy, rfl⟩ | ⟨p, rfl⟩
      · rcases csMeasPort_cases xy with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact (csMeasVinp_apply_inlPort (α_ X Y Z).hom _ _
            (TypedFinSet.inlPort (TypedFinSet.inlPort p))
            (q := TypedFinSet.inlPort p) (by simp) rfl).trans rfl
        · exact (csMeasVinp_apply_inlPort (α_ X Y Z).hom _ _
            (TypedFinSet.inlPort (TypedFinSet.inrPort p))
            (q := TypedFinSet.inrPort (TypedFinSet.inlPort p)) (by simp) rfl).trans rfl
      · exact (csMeasVinp_apply_inlPort (α_ X Y Z).hom _ _ (TypedFinSet.inrPort p)
          (q := TypedFinSet.inrPort (TypedFinSet.inrPort p)) (by simp) rfl).trans rfl
    rw [hvin]
    simp only [MeasurableEquiv.apply_symm_apply]
    rfl

/-- Left unitor isomorphism `(unit ⊠ F).wire (λ_ X).hom ≅ F`. -/
def isoLeftUnit {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) :
    Iso ((MeasurableSystem.unit.par F).wire (λ_ X).hom) F where
  equiv := punitProdMeasurableEquiv F.State
  map_measure := by
    rw [wire_measure, par_measure, unit_measure]
    change Measure.map Prod.snd ((Measure.dirac PUnit.unit).prod F.measure) = F.measure
    rw [Measure.dirac_prod, Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  readout_eq s := by
    rcases s with ⟨u, s⟩
    dsimp only [wire, par, unit]
    funext (p : X.outp.ports)
    rw [csMeasVoutp_apply_of_eq (λ_ X).hom _ p (q := TypedFinSet.inrPort p) (by simp) rfl]
    rfl
  update_eq a s := by
    rcases s with ⟨u, s⟩
    dsimp only [wire, par, unit]
    have hvin : csMeasVinp (λ_ X).hom
        (a, (csMeasParOutEquiv (Box.closed CSMeasCat.{w}) X).symm
          (csMeasEmptyEquiv.symm PUnit.unit, F.readout s)) =
        (csMeasParInEquiv (Box.closed CSMeasCat.{w}) X).symm
          (csMeasEmptyEquiv.symm PUnit.unit, a) := by
      funext (p : ((Box.closed CSMeasCat.{w}).par X).inp.ports)
      rcases csMeasPort_cases p with ⟨e, rfl⟩ | ⟨p, rfl⟩
      · exact Empty.elim e
      · exact (csMeasVinp_apply_inlPort (λ_ X).hom a _ (TypedFinSet.inrPort p)
          (q := p) (by simp) rfl).trans rfl
    rw [hvin]
    simp only [MeasurableEquiv.apply_symm_apply]
    rfl

/-- Right unitor isomorphism `(F ⊠ unit).wire (ρ_ X).hom ≅ F`. -/
def isoRightUnit {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) :
    Iso ((F.par MeasurableSystem.unit).wire (ρ_ X).hom) F where
  equiv := prodPUnitMeasurableEquiv F.State
  map_measure := by
    rw [wire_measure, par_measure, unit_measure]
    change Measure.map Prod.fst (F.measure.prod (Measure.dirac PUnit.unit)) = F.measure
    rw [Measure.prod_dirac, Measure.map_map measurable_fst measurable_prodMk_right]
    exact Measure.map_id
  readout_eq s := by
    rcases s with ⟨s, u⟩
    dsimp only [wire, par, unit]
    funext (p : X.outp.ports)
    rw [csMeasVoutp_apply_of_eq (ρ_ X).hom _ p (q := TypedFinSet.inlPort p) (by simp) rfl]
    rfl
  update_eq a s := by
    rcases s with ⟨s, u⟩
    dsimp only [wire, par, unit]
    have hvin : csMeasVinp (ρ_ X).hom
        (a, (csMeasParOutEquiv X (Box.closed CSMeasCat.{w})).symm
          (F.readout s, csMeasEmptyEquiv.symm PUnit.unit)) =
        (csMeasParInEquiv X (Box.closed CSMeasCat.{w})).symm
          (a, csMeasEmptyEquiv.symm PUnit.unit) := by
      funext (p : (X.par (Box.closed CSMeasCat.{w})).inp.ports)
      rcases csMeasPort_cases p with ⟨p, rfl⟩ | ⟨e, rfl⟩
      · exact (csMeasVinp_apply_inlPort (ρ_ X).hom a _ (TypedFinSet.inlPort p)
          (q := p) (by simp) rfl).trans rfl
      · exact Empty.elim e
    rw [hvin]
    simp only [MeasurableEquiv.apply_symm_apply]
    rfl

/-- Braiding isomorphism `(F₁ ⊠ F₂).wire (β_ X Y).hom ≅ F₂ ⊠ F₁`. -/
def isoBraiding {X Y : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X) (F₂ : MeasurableSystem Y) :
    Iso ((F₁.par F₂).wire (β_ X Y).hom) (F₂.par F₁) where
  equiv := MeasurableEquiv.prodComm
  map_measure := by
    rw [wire_measure, par_measure, par_measure]
    exact Measure.prod_swap
  readout_eq s := by
    rcases s with ⟨s₁, s₂⟩
    dsimp only [wire, par]
    funext (p : (Y.par X).outp.ports)
    rcases csMeasPort_cases p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [csMeasVoutp_apply_of_eq (β_ X Y).hom _ (TypedFinSet.inlPort p)
        (q := TypedFinSet.inrPort p) (by simp) rfl]
      rfl
    · rw [csMeasVoutp_apply_of_eq (β_ X Y).hom _ (TypedFinSet.inrPort p)
        (q := TypedFinSet.inlPort p) (by simp) rfl]
      rfl
  update_eq a s := by
    rcases s with ⟨s₁, s₂⟩
    dsimp only [wire, par]
    obtain ⟨⟨ay, ax⟩, rfl⟩ := (csMeasParInEquiv Y X).symm.surjective a
    have hvin : csMeasVinp (β_ X Y).hom
        ((csMeasParInEquiv Y X).symm (ay, ax),
          (csMeasParOutEquiv X Y).symm (F₁.readout s₁, F₂.readout s₂)) =
        (csMeasParInEquiv X Y).symm (ax, ay) := by
      funext (p : (X.par Y).inp.ports)
      rcases csMeasPort_cases p with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact (csMeasVinp_apply_inlPort (β_ X Y).hom _ _ (TypedFinSet.inlPort p)
          (q := TypedFinSet.inrPort p) (by simp) rfl).trans rfl
      · exact (csMeasVinp_apply_inlPort (β_ X Y).hom _ _ (TypedFinSet.inrPort p)
          (q := TypedFinSet.inlPort p) (by simp) rfl).trans rfl
    rw [hvin]
    simp only [MeasurableEquiv.apply_symm_apply]
    rfl

/-- Setoid of isomorphism classes on `MeasurableSystem X`. -/
@[expose] def isoSetoid (X : Box CSMeasCat.{w}) : Setoid (MeasurableSystem X) where
  r F₁ F₂ := Nonempty (Iso F₁ F₂)
  iseqv :=
    { refl := fun F ↦ ⟨Iso.refl F⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

end MeasurableSystem

/-! ### 7. Quotient by Isomorphism and Symmetric Monoidal Functor `MS` (Theorem 4.14) -/

/-- The type of isomorphism classes of open measurable dynamical systems on a `CSMeasCat`-box. -/
@[expose] def MSQuot (X : Box CSMeasCat.{w}) : Type (w + 1) :=
  Quotient (MeasurableSystem.isoSetoid X)

namespace MSQuot

/-- Canonical projection of a measurable system to its isomorphism class. -/
def mk {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) : MSQuot X :=
  Quotient.mk (MeasurableSystem.isoSetoid X) F

/-- Induction principle for `MSQuot X`. -/
@[elab_as_elim]
private lemma ind {X : Box CSMeasCat.{w}} {motive : MSQuot X → Prop}
    (h : ∀ F, motive (mk F)) (q : MSQuot X) : motive q :=
  Quotient.ind h q

/-- Existence of a representative in `MSQuot`. -/
lemma exists_mk {X : Box CSMeasCat.{w}} (q : MSQuot X) : ∃ F, mk F = q :=
  ind (fun F ↦ ⟨F, rfl⟩) q


/-- Lift an isomorphism-invariant function on `MeasurableSystem X` to `MSQuot X`. -/
def lift {X : Box CSMeasCat.{w}} {α : Sort*} (f : MeasurableSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (MeasurableSystem.Iso F₁ F₂) → f F₁ = f F₂) :
    MSQuot X → α :=
  Quotient.lift f hf

lemma sound {X : Box CSMeasCat.{w}} {F₁ F₂ : MeasurableSystem X}
    (e : MeasurableSystem.Iso F₁ F₂) : mk F₁ = mk F₂ :=
  Quotient.sound ⟨e⟩

@[simp]
lemma lift_mk {X : Box CSMeasCat.{w}} {α : Sort*} (f : MeasurableSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (MeasurableSystem.Iso F₁ F₂) → f F₁ = f F₂)
    (F : MeasurableSystem X) : lift f hf (mk F) = f F := by rfl

@[simp]
lemma mk_eq_iff {X : Box CSMeasCat.{w}} {F₁ F₂ : MeasurableSystem X} :
    mk F₁ = mk F₂ ↔ Nonempty (MeasurableSystem.Iso F₁ F₂) :=
  Quotient.eq (r := MeasurableSystem.isoSetoid X)

/-- The unit isomorphism class on the closed box `□`. -/
noncomputable def unit : MSQuot (Box.closed CSMeasCat.{w}) :=
  mk MeasurableSystem.unit

/-- Wiring action `MS(φ) : MSQuot X → MSQuot Y` on isomorphism classes. -/
def wire {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) : MSQuot X → MSQuot Y :=
  Quotient.map (MeasurableSystem.wire φ) fun _ _ ⟨e⟩ ↦ ⟨e.wire φ⟩

/-- Parallel composition on isomorphism classes. -/
noncomputable def par {X₁ X₂ : Box CSMeasCat.{w}} :
    MSQuot X₁ → MSQuot X₂ → MSQuot (X₁.par X₂) :=
  Quotient.map₂ MeasurableSystem.par fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨e₁.par e₂⟩

@[simp] lemma wire_mk {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) (F : MeasurableSystem X) :
    wire φ (mk F) = mk (F.wire φ) := by rfl

@[simp] lemma par_mk {X₁ X₂ : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂) :
    par (mk F₁) (mk F₂) = mk (F₁.par F₂) := by rfl

@[simp]
lemma wire_id {X : Box CSMeasCat.{w}} (q : MSQuot X) : wire (𝟙 X) q = q :=
  ind (fun F ↦ by simp) q

lemma wire_comp {X Y Z : Box CSMeasCat.{w}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (q : MSQuot X) :
    wire ψ (wire φ q) = wire (φ ≫ ψ) q :=
  ind (fun F ↦ by simp [MeasurableSystem.wire_comp]) q

lemma wire_par {X₁ Y₁ X₂ Y₂ : Box CSMeasCat.{w}} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (q₁ : MSQuot X₁) (q₂ : MSQuot X₂) :
    wire (WiringDiagram.par φ₁ φ₂) (par q₁ q₂) = par (wire φ₁ q₁) (wire φ₂ q₂) :=
  ind (fun F₁ ↦ ind (fun F₂ ↦ by simp [MeasurableSystem.wire_par]) q₂) q₁

/-- Steady-state measure descended to isomorphism classes of measurable systems. -/
noncomputable def steadyStateMeasure {X : Box CSMeasCat.{w}} (q : MSQuot X)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) : ENNReal :=
  lift (fun F ↦ F.steadyStateMeasure a b) (fun _ _ ⟨e⟩ ↦ e.steadyStateMeasure_eq a b) q

@[simp]
lemma steadyStateMeasure_mk {X : Box CSMeasCat.{w}} (F : MeasurableSystem X)
    (a : csMeasBoxIn X) (b : csMeasBoxOut X) :
    (mk F).steadyStateMeasure a b = F.steadyStateMeasure a b := by rfl

end MSQuot

/-- The functor `MS : Box CSMeasCat ⥤ Type (w + 1)`
(Theorem 4.14). -/
@[expose] def MSFunctor : Box CSMeasCat.{w} ⥤ Type (w + 1) where
  obj := MSQuot
  map φ := ↾MSQuot.wire φ
  map_id X := by ext q; exact MSQuot.wire_id q
  map_comp φ ψ := by ext q; exact (MSQuot.wire_comp φ ψ q).symm

@[simp] lemma MSFunctor_obj (X : Box CSMeasCat.{w}) : (MSFunctor.{w}).obj X = MSQuot X := by rfl

@[simp] lemma MSFunctor_map {X Y : Box CSMeasCat.{w}} (φ : X ⟶ Y) :
    (MSFunctor.{w}).map φ = ↾MSQuot.wire φ := by rfl

/-- Lax monoidal structure on `MSFunctor` (Theorem 4.14). -/
noncomputable instance instLaxMonoidalMSFunctor : (MSFunctor.{w}).LaxMonoidal where
  ε := ↾fun _ : PUnit.{w + 2} ↦ MSQuot.unit
  μ X Y := ↾fun p : MSQuot X × MSQuot Y ↦ MSQuot.par p.1 p.2
  μ_natural_left {X Y} φ X' := by
    ext ⟨q₁, q₂⟩
    refine MSQuot.ind (fun F₁ ↦ MSQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    have h := MeasurableSystem.wire_par φ (𝟙 X') F₁ F₂
    rw [MeasurableSystem.wire_id] at h
    exact congrArg MSQuot.mk h.symm
  μ_natural_right {X' Y} Z φ := by
    ext ⟨q₁, q₂⟩
    refine MSQuot.ind (fun F₁ ↦ MSQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    have h := MeasurableSystem.wire_par (𝟙 Z) φ F₁ F₂
    rw [MeasurableSystem.wire_id] at h
    exact congrArg MSQuot.mk h.symm
  associativity X Y Z := by
    ext ⟨⟨q₁, q₂⟩, q₃⟩
    refine MSQuot.ind (fun F₁ ↦ MSQuot.ind (fun F₂ ↦ MSQuot.ind (fun F₃ ↦ ?_) q₃) q₂) q₁
    exact MSQuot.sound (MeasurableSystem.isoParAssoc F₁ F₂ F₃)
  left_unitality X := by
    ext ⟨_, q⟩
    refine MSQuot.ind (fun F ↦ ?_) q
    exact (MSQuot.sound (MeasurableSystem.isoLeftUnit F)).symm
  right_unitality X := by
    ext ⟨q, _⟩
    refine MSQuot.ind (fun F ↦ ?_) q
    exact (MSQuot.sound (MeasurableSystem.isoRightUnit F)).symm

/-- Lax braided (symmetric monoidal) structure on `MSFunctor`
(Theorem 4.14). -/
noncomputable instance instLaxBraidedMSFunctor : (MSFunctor.{w}).LaxBraided where
  braided X Y := by
    ext ⟨q₁, q₂⟩
    refine MSQuot.ind (fun F₁ ↦ MSQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    exact MSQuot.sound (MeasurableSystem.isoBraiding F₁ F₂)

@[simp]
lemma laxMonoidal_MSFunctor_ε :
    Functor.LaxMonoidal.ε MSFunctor.{w} = ↾fun _ : PUnit.{w + 2} ↦ MSQuot.unit := by rfl

@[simp]
lemma laxMonoidal_MSFunctor_μ (X Y : Box CSMeasCat.{w}) :
    Functor.LaxMonoidal.μ MSFunctor.{w} X Y =
      ↾fun p : MSQuot X × MSQuot Y ↦ MSQuot.par p.1 p.2 := by rfl

lemma MSFunctor.ε_apply (u : PUnit.{w + 2}) :
    Functor.LaxMonoidal.ε MSFunctor.{w} u = MSQuot.unit := by rfl

lemma MSFunctor.μ_apply (X Y : Box CSMeasCat.{w}) (p : MSQuot X × MSQuot Y) :
    Functor.LaxMonoidal.μ MSFunctor.{w} X Y p = MSQuot.par p.1 p.2 := by rfl

end Papers.arxiv_1512_00802
