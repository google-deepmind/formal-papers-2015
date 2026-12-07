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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_1512_00802.WiringDepProd

/-!
# Open Discrete Dynamical Systems and Symmetric Monoidal Wiring Functor

Formalizes open discrete dynamical systems, stream processing, steady states, parallel
composition, wiring, and the symmetric monoidal functor `DS : W_Set ⥤ Type` from Chapters 2 and 4
of David I. Spivak, *The steady states of coupled dynamical systems compose according to matrix
arithmetic* (`arXiv:1512.00802v2`), proved under standard Lean axioms:

1. **Discrete systems** (`DiscreteSystem`, `DiscreteSystem.ofSingle`): triples `(S, readout,
   update)` inhabiting a `Type`-box `X`.
2. **Initialized discrete systems and stream processors** (`InitializedDiscreteSystem`,
   `streamState`, `streamOutput`, `runStates`, `runOutputs`): infinite stream evaluation and
   finite-list trajectory evaluation with agreement lemmas.
3. **Steady states** (`DiscreteSystem.steadyStateSet`, `DiscreteSystem.steadyStateCount`):
   sets and cardinalities of `(a, b)`-steady states.
4. **Unit, parallel composition, and wiring** (`DiscreteSystem.unit`, `DiscreteSystem.par`,
   `DiscreteSystem.wire`, `wire_id`, `wire_comp`, `wire_par`): strict functoriality and parallel
   compatibility on raw discrete systems.
5. **Isomorphisms and symmetric monoidal functor** (`DiscreteSystem.Iso`, `DSQuot`, `DSFunctor`,
   `instLaxMonoidalDSFunctor`, `instLaxBraidedDSFunctor`): state-space isomorphisms, coherence
   isomorphisms, quotient by isomorphism, and lax symmetric monoidal functor structure.

## Main declarations

- `Papers.arxiv_1512_00802.DiscreteSystem`
- `Papers.arxiv_1512_00802.InitializedDiscreteSystem`
- `Papers.arxiv_1512_00802.DiscreteSystem.steadyStateSet`
- `Papers.arxiv_1512_00802.DiscreteSystem.steadyStateCount`
- `Papers.arxiv_1512_00802.DiscreteSystem.par`, `Papers.arxiv_1512_00802.DiscreteSystem.wire`
- `Papers.arxiv_1512_00802.DiscreteSystem.wire_id`, `DiscreteSystem.wire_comp`,
  `DiscreteSystem.wire_par`
- `Papers.arxiv_1512_00802.DiscreteSystem.Iso`, `Papers.arxiv_1512_00802.DSQuot`
- `Papers.arxiv_1512_00802.DSFunctor`, `Papers.arxiv_1512_00802.instLaxMonoidalDSFunctor`,
  `Papers.arxiv_1512_00802.instLaxBraidedDSFunctor`

## Source correspondence

- Definition 2.1, Definition 4.1 (`DS--Invariant.tex:406-418`, `1694-1699`):
  `DiscreteSystem`, `DiscreteSystem.ofSingle`, `InitializedDiscreteSystem`.
- Definition 2.4 (`DS--Invariant.tex:432-438`): `DiscreteSystem.steadyStateSet`,
  `DiscreteSystem.steadyStateCount`.
- Stream processing (`DS--Invariant.tex:637-642`): `InitializedDiscreteSystem.streamState`,
  `InitializedDiscreteSystem.streamOutput`, `InitializedDiscreteSystem.runStates`,
  `InitializedDiscreteSystem.runOutputs`.
- Definition 4.6 (`DS--Invariant.tex:1754-1773`): `DiscreteSystem.unit`,
  `DiscreteSystem.par`.
- Definition 4.11 (`DS--Invariant.tex:1830-1837`): `DiscreteSystem.wire`.
- Theorem 4.12 (`DS--Invariant.tex:1839-1863`): `DiscreteSystem.wire_id`,
  `DiscreteSystem.wire_comp`, `DiscreteSystem.wire_par`, `DSFunctor`,
  `instLaxMonoidalDSFunctor`, `instLaxBraidedDSFunctor`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory

universe w

/-! ### 1. Open Discrete Dynamical Systems -/

/-- An open discrete dynamical system `(S, readout, update)` inhabiting a `Type`-box `X`
(Definitions 2.1, 4.1). -/
structure DiscreteSystem (X : Box (Type w)) where
  /-- The state set `S`. -/
  State : Type w
  /-- The readout function `S → X.outVal`. -/
  readout : State → X.outVal
  /-- The update function `X.inVal × S → S`. -/
  update : X.inVal × State → State

namespace DiscreteSystem

private lemma mk_eq_mk {X : Box (Type w)} {S : Type w}
    {r₁ r₂ : S → X.outVal} {u₁ u₂ : X.inVal × S → S}
    (hr : r₁ = r₂) (hu : u₁ = u₂) :
    DiscreteSystem.mk S r₁ u₁ = DiscreteSystem.mk S r₂ u₂ := by
  subst hr
  subst hu
  rfl

/-- Construct a discrete system on the single-port box `Box.ofSingle A B` from a state set `S`,
readout `rdt : S → B`, and update `upd : A × S → S` (Definition 2.1). -/
@[expose] def ofSingle {A B : Type w} (S : Type w) (rdt : S → B) (upd : A × S → S) :
    DiscreteSystem (Box.ofSingle A B) where
  State := S
  readout s := (typeProdSingleEquiv B).symm (rdt s)
  update p := upd (typeProdSingleEquiv A p.1, p.2)

@[simp]
lemma ofSingle_readout {A B : Type w} (S : Type w) (rdt : S → B) (upd : A × S → S) (s : S) :
    (ofSingle S rdt upd).readout s = (typeProdSingleEquiv B).symm (rdt s) :=
  rfl

@[simp]
lemma ofSingle_update {A B : Type w} (S : Type w) (rdt : S → B) (upd : A × S → S)
    (p : (Box.ofSingle A B).inVal × S) :
    (ofSingle S rdt upd).update p = upd (typeProdSingleEquiv A p.1, p.2) :=
  rfl

/-- Finite state trajectory `[s, s₁, ..., sₖ]` of a discrete system starting at `s` under an input
list `xs`. -/
def runStatesFrom {X : Box (Type w)} (F : DiscreteSystem X) :
    F.State → List X.inVal → List F.State
  | s, [] => [s]
  | s, a :: xs => s :: F.runStatesFrom (F.update (a, s)) xs

@[simp]
lemma runStatesFrom_nil {X : Box (Type w)} (F : DiscreteSystem X) (s : F.State) :
    F.runStatesFrom s [] = [s] := by rfl

@[simp]
lemma runStatesFrom_cons {X : Box (Type w)} (F : DiscreteSystem X) (s : F.State)
    (a : X.inVal) (xs : List X.inVal) :
    F.runStatesFrom s (a :: xs) = s :: F.runStatesFrom (F.update (a, s)) xs := by rfl

@[simp]
lemma runStatesFrom_length {X : Box (Type w)} (F : DiscreteSystem X)
    (s : F.State) (xs : List X.inVal) :
    (F.runStatesFrom s xs).length = xs.length + 1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    dsimp only [DiscreteSystem.runStatesFrom]
    exact congrArg (· + 1) (ih (F.update (a, s)))

/-! ### 2. Steady States -/

/-- The set of `(a, b)`-steady states of a discrete system `F`, consisting of states `s` with
`F.readout s = b` and `F.update (a, s) = s` (Definition 2.4). -/
def steadyStateSet {X : Box (Type w)} (F : DiscreteSystem X)
    (a : X.inVal) (b : X.outVal) : Set F.State :=
  {s | F.readout s = b ∧ F.update (a, s) = s}

/-- The number of `(a, b)`-steady states of a discrete system `F`, valued in `ℕ∞`
(Definition 2.4). -/
noncomputable def steadyStateCount {X : Box (Type w)} (F : DiscreteSystem X)
    (a : X.inVal) (b : X.outVal) : ℕ∞ :=
  (F.steadyStateSet a b).encard

@[simp]
lemma mem_steadyStateSet {X : Box (Type w)} (F : DiscreteSystem X)
    (a : X.inVal) (b : X.outVal) (s : F.State) :
    s ∈ F.steadyStateSet a b ↔ F.readout s = b ∧ F.update (a, s) = s := by rfl

lemma steadyStateCount_eq_encard {X : Box (Type w)} (F : DiscreteSystem X)
    (a : X.inVal) (b : X.outVal) :
    F.steadyStateCount a b = (F.steadyStateSet a b).encard := by rfl

lemma mem_steadyStateSet_ofSingle {A B : Type w} (S : Type w) (rdt : S → B) (upd : A × S → S)
    (a : (Box.ofSingle A B).inVal) (b : (Box.ofSingle A B).outVal) (s : S) :
    s ∈ (ofSingle S rdt upd).steadyStateSet a b ↔
      rdt s = typeProdSingleEquiv B b ∧ upd (typeProdSingleEquiv A a, s) = s := by
  change (typeProdSingleEquiv B).symm (rdt s) = b ∧ upd (typeProdSingleEquiv A a, s) = s ↔ _
  rw [(typeProdSingleEquiv B).symm_apply_eq]

end DiscreteSystem

/-! ### 3. Initialized Discrete Systems and Stream Processing -/

/-- An initialized discrete dynamical system on a `Type`-box `X`, equipping a `DiscreteSystem X`
with a chosen initial state `init`. -/
structure InitializedDiscreteSystem (X : Box (Type w)) extends DiscreteSystem X where
  /-- The chosen initial state `s₀`. -/
  init : State

namespace InitializedDiscreteSystem

/-- Construct an initialized discrete system on the single-port box `Box.ofSingle A B`. -/
@[expose] def ofSingle {A B : Type w} (S : Type w) (init : S)
    (rdt : S → B) (upd : A × S → S) :
    InitializedDiscreteSystem (Box.ofSingle A B) where
  toDiscreteSystem := DiscreteSystem.ofSingle S rdt upd
  init := init

@[simp]
lemma ofSingle_init {A B : Type w} (S : Type w) (init : S)
    (rdt : S → B) (upd : A × S → S) :
    (ofSingle S init rdt upd).init = init :=
  rfl

/-- State stream `(s₀, s₁, s₂, ...)` produced by an initialized discrete system from an input
stream `inp : ℕ → X.inVal`, with `s₀ = F.init` and `s_{n+1} = F.update (inp n, s_n)`. -/
def streamState {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) : ℕ → F.State
  | 0 => F.init
  | n + 1 => F.update (inp n, F.streamState inp n)

/-- Output stream `(b₀, b₁, b₂, ...)` produced by an initialized discrete system from an input
stream `inp : ℕ → X.inVal`, with `b_n = F.readout (F.streamState inp n)`. -/
def streamOutput {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) (n : ℕ) : X.outVal :=
  F.readout (F.streamState inp n)

@[simp]
lemma streamState_zero {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) :
    F.streamState inp 0 = F.init := by
  rfl

@[simp]
lemma streamState_succ {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) (n : ℕ) :
    F.streamState inp (n + 1) = F.update (inp n, F.streamState inp n) := by
  rfl

@[simp]
lemma streamOutput_apply {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) (n : ℕ) :
    F.streamOutput inp n = F.readout (F.streamState inp n) := by
  rfl

/-- Finite state trajectory `[s₀, s₁, ..., sₖ]` of length `xs.length + 1` produced from a finite
input list `xs`. -/
def runStates {X : Box (Type w)} (F : InitializedDiscreteSystem X) (xs : List X.inVal) :
    List F.State :=
  F.toDiscreteSystem.runStatesFrom F.init xs

/-- Finite output trajectory `[b₀, b₁, ..., bₖ]` of length `xs.length + 1` produced from a finite
input list `xs`. -/
def runOutputs {X : Box (Type w)} (F : InitializedDiscreteSystem X) (xs : List X.inVal) :
    List X.outVal :=
  (F.runStates xs).map F.readout

@[simp]
lemma runStates_nil {X : Box (Type w)} (F : InitializedDiscreteSystem X) :
    F.runStates [] = [F.init] := by
  rfl

@[simp]
lemma runStates_cons {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (a : X.inVal) (xs : List X.inVal) :
    F.runStates (a :: xs) =
      F.init :: F.toDiscreteSystem.runStatesFrom (F.update (a, F.init)) xs := by
  rfl

@[simp]
lemma runStates_length {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (xs : List X.inVal) :
    (F.runStates xs).length = xs.length + 1 :=
  F.toDiscreteSystem.runStatesFrom_length F.init xs

@[simp]
lemma runOutputs_eq {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (xs : List X.inVal) :
    F.runOutputs xs = (F.runStates xs).map F.readout := by
  rfl

lemma runOutputs_length {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (xs : List X.inVal) :
    (F.runOutputs xs).length = xs.length + 1 := by
  simp

private lemma streamState_shift {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) (n : ℕ) :
    InitializedDiscreteSystem.streamState
      { toDiscreteSystem := F.toDiscreteSystem, init := F.update (inp 0, F.init) }
      (fun k ↦ inp (k + 1)) n = F.streamState inp (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [streamState_succ]
    exact congrArg (fun s ↦ F.update (inp (n + 1), s)) ih

/-- Elementwise agreement between `runStates` on a finite input list `xs` and `streamState` on any
infinite stream `inp` extending `xs`. -/
theorem runStates_getElem_eq_streamState {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (xs : List X.inVal) (inp : ℕ → X.inVal)
    (h : ∀ (i : ℕ) (hi : i < xs.length), inp i = xs[i])
    (i : ℕ) (hi : i < (F.runStates xs).length) :
    (F.runStates xs)[i] = F.streamState inp i := by
  induction xs generalizing F inp i with
  | nil =>
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have ha : inp 0 = a := h 0 (Nat.zero_lt_succ _)
      let F' : InitializedDiscreteSystem X :=
        { toDiscreteSystem := F.toDiscreteSystem, init := F.update (a, F.init) }
      have hj : j < (F'.runStates xs).length := by
        simpa [F', runStates_length] using hi
      have h' : ∀ (k : ℕ) (hk : k < xs.length), inp (k + 1) = xs[k] :=
        fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)
      have hstep := ih F' (fun k ↦ inp (k + 1)) h' j hj
      have hshift : F'.streamState (fun k ↦ inp (k + 1)) j = F.streamState inp (j + 1) := by
        dsimp only [F']
        rw [← ha]
        exact streamState_shift F inp j
      exact hstep.trans hshift

/-- Elementwise agreement between `runOutputs` on a finite input list `xs` and `streamOutput` on
any infinite stream `inp` extending `xs`. -/
theorem runOutputs_getElem_eq_streamOutput {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (xs : List X.inVal) (inp : ℕ → X.inVal)
    (h : ∀ (i : ℕ) (hi : i < xs.length), inp i = xs[i])
    (i : ℕ) (hi : i < (F.runOutputs xs).length) :
    (F.runOutputs xs)[i] = F.streamOutput inp i := by
  have hi' : i < (F.runStates xs).length := by simpa using hi
  simpa [runOutputs_eq, streamOutput_apply] using
    congrArg F.readout (F.runStates_getElem_eq_streamState xs inp h i hi')

/-- Prefix agreement between `runStates` and `streamState` on `List.ofFn`. -/
theorem runStates_ofFn {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) (k : ℕ) :
    F.runStates (List.ofFn fun i : Fin k ↦ inp i) =
      List.ofFn fun i : Fin (k + 1) ↦ F.streamState inp i := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]
  exact F.runStates_getElem_eq_streamState (List.ofFn fun j : Fin k ↦ inp j) inp
    (fun j hj ↦ by simp) i hi₁

/-- Prefix agreement between `runOutputs` and `streamOutput` on `List.ofFn`. -/
theorem runOutputs_ofFn {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (inp : ℕ → X.inVal) (k : ℕ) :
    F.runOutputs (List.ofFn fun i : Fin k ↦ inp i) =
      List.ofFn fun i : Fin (k + 1) ↦ F.streamOutput inp i := by
  rw [runOutputs_eq, runStates_ofFn, List.map_ofFn]
  rfl

/-- Starting in an `(a, b)`-steady state under constant input `a` holds the state constant at
`F.init`. -/
theorem streamState_const_of_steadyState {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (a : X.inVal) (b : X.outVal) (hs : F.init ∈ F.toDiscreteSystem.steadyStateSet a b) (n : ℕ) :
    F.streamState (fun _ ↦ a) n = F.init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [streamState_succ, ih]
    exact hs.2

/-- Starting in an `(a, b)`-steady state under constant input `a` produces constant output `b`. -/
theorem streamOutput_const_of_steadyState {X : Box (Type w)} (F : InitializedDiscreteSystem X)
    (a : X.inVal) (b : X.outVal) (hs : F.init ∈ F.toDiscreteSystem.steadyStateSet a b) (n : ℕ) :
    F.streamOutput (fun _ ↦ a) n = b := by
  rw [streamOutput_apply, F.streamState_const_of_steadyState a b hs n]
  exact hs.1

end InitializedDiscreteSystem

/-! ### 4. Unit, Parallel Composition, and Wiring -/

namespace DiscreteSystem

private lemma closed_outVal_eq (x y : (Box.closed (Type w)).outVal) : x = y :=
  funext fun e ↦ TypedFinSet.emptyElim e

/-- The trivial discrete system on the closed box `□`, with singleton state space `PUnit`
(Definition 4.6). -/
@[expose] def unit : DiscreteSystem (Box.closed (Type w)) where
  State := PUnit.{w + 1}
  readout _ := typeProdEmptyEquiv.symm (PUnit.unit : PUnit.{1})
  update _ := PUnit.unit

@[simp]
lemma unit_readout (s : PUnit.{w + 1}) :
    (unit.{w}).readout s = typeProdEmptyEquiv.symm (PUnit.unit : PUnit.{1}) :=
  rfl

@[simp]
lemma unit_update (p : (Box.closed (Type w)).inVal × PUnit.{w + 1}) :
    (unit.{w}).update p = PUnit.unit :=
  rfl

/-- Parallel composition `F₁ ⊠ F₂` of discrete systems on `X₁` and `X₂`
(Definition 4.6). -/
@[expose] def par {X₁ X₂ : Box (Type w)}
    (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂) :
    DiscreteSystem (X₁.par X₂) where
  State := F₁.State × F₂.State
  readout s := (X₁.parOutEquiv X₂).symm (F₁.readout s.1, F₂.readout s.2)
  update p :=
    let a := X₁.parInEquiv X₂ p.1
    (F₁.update (a.1, p.2.1), F₂.update (a.2, p.2.2))

@[simp]
lemma par_readout {X₁ X₂ : Box (Type w)}
    (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂) (s : F₁.State × F₂.State) :
    (F₁.par F₂).readout s = (X₁.parOutEquiv X₂).symm (F₁.readout s.1, F₂.readout s.2) :=
  rfl

@[simp]
lemma par_update {X₁ X₂ : Box (Type w)}
    (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂)
    (p : (X₁.par X₂).inVal × (F₁.State × F₂.State)) :
    (F₁.par F₂).update p =
      (F₁.update ((X₁.parInEquiv X₂ p.1).1, p.2.1),
        F₂.update ((X₁.parInEquiv X₂ p.1).2, p.2.2)) :=
  rfl

/-- Wiring application `DS(φ)(F)` of a `Type`-wiring diagram `φ : X ⟶ Y` to a discrete system
`F` on `X` (Definition 4.11, Eq. (18)). -/
@[expose] def wire {X Y : Box (Type w)} (φ : X ⟶ Y) (F : DiscreteSystem X) :
    DiscreteSystem Y where
  State := F.State
  readout s := voutp φ (F.readout s)
  update p := F.update (vinp φ (p.1, F.readout p.2), p.2)

@[simp]
lemma wire_readout {X Y : Box (Type w)} (φ : X ⟶ Y) (F : DiscreteSystem X) (s : F.State) :
    (F.wire φ).readout s = voutp φ (F.readout s) :=
  rfl

@[simp]
lemma wire_update {X Y : Box (Type w)} (φ : X ⟶ Y) (F : DiscreteSystem X)
    (p : Y.inVal × F.State) :
    (F.wire φ).update p = F.update (vinp φ (p.1, F.readout p.2), p.2) :=
  rfl

/-- Strict identity law for wiring discrete systems: `F.wire (𝟙 X) = F`. -/
@[simp]
theorem wire_id {X : Box (Type w)} (F : DiscreteSystem X) : F.wire (𝟙 X) = F := by
  cases F with
  | mk S rdt upd =>
    refine mk_eq_mk ?_ ?_
    · funext s
      simp
    · funext ⟨a, s⟩
      simp

/-- Strict composition law for wiring discrete systems:
`(F.wire φ).wire ψ = F.wire (φ ≫ ψ)` (Theorem 4.12). -/
theorem wire_comp {X Y Z : Box (Type w)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (F : DiscreteSystem X) :
    (F.wire φ).wire ψ = F.wire (φ ≫ ψ) := by
  cases F with
  | mk S rdt upd =>
    refine mk_eq_mk ?_ ?_
    · funext s
      simp [wire]
    · funext ⟨z, s⟩
      simp [wire]

/-- Strict parallel compatibility for wiring discrete systems:
`(F₁.par F₂).wire (WiringDiagram.par φ₁ φ₂) = (F₁.wire φ₁).par (F₂.wire φ₂)`
(Theorem 4.12). -/
theorem wire_par {X₁ Y₁ X₂ Y₂ : Box (Type w)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂) :
    (F₁.par F₂).wire (WiringDiagram.par φ₁ φ₂) = (F₁.wire φ₁).par (F₂.wire φ₂) := by
  cases F₁ with
  | mk S₁ rdt₁ upd₁ =>
    cases F₂ with
    | mk S₂ rdt₂ upd₂ =>
      refine mk_eq_mk ?_ ?_
      · funext ⟨s₁, s₂⟩
        apply (Y₁.parOutEquiv Y₂).injective
        simp [wire, par]
      · funext ⟨y, s₁, s₂⟩
        obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Y₁.parInEquiv Y₂).symm.surjective y
        simp only [wire, par, vinp_par, Equiv.apply_symm_apply]

/-! ### 5. Isomorphisms and Coherence -/

/-- An isomorphism between two discrete systems on the same box `X` is a state-space bijection
commuting with readout and update. -/
structure Iso {X : Box (Type w)} (F₁ F₂ : DiscreteSystem X) where
  /-- Bijection between state spaces. -/
  equiv : F₁.State ≃ F₂.State
  /-- Compatibility with readout functions. -/
  readout_eq : ∀ s, F₂.readout (equiv s) = F₁.readout s
  /-- Compatibility with update functions. -/
  update_eq : ∀ a s, F₂.update (a, equiv s) = equiv (F₁.update (a, s))

namespace Iso

/-- Identity isomorphism of a discrete system. -/
def refl {X : Box (Type w)} (F : DiscreteSystem X) : Iso F F where
  equiv := Equiv.refl F.State
  readout_eq _ := rfl
  update_eq _ _ := rfl

/-- Inverse of a discrete system isomorphism. -/
def symm {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} (e : Iso F₁ F₂) : Iso F₂ F₁ where
  equiv := e.equiv.symm
  readout_eq s := by
    rw [← e.readout_eq (e.equiv.symm s), e.equiv.apply_symm_apply]
  update_eq a s := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply, ← e.update_eq, e.equiv.apply_symm_apply]

/-- Composition of discrete system isomorphisms. -/
def trans {X : Box (Type w)} {F₁ F₂ F₃ : DiscreteSystem X}
    (e₁ : Iso F₁ F₂) (e₂ : Iso F₂ F₃) : Iso F₁ F₃ where
  equiv := e₁.equiv.trans e₂.equiv
  readout_eq s := by simp [e₂.readout_eq, e₁.readout_eq]
  update_eq a s := by simp [e₂.update_eq, e₁.update_eq]

/-- Isomorphism induced by wiring both sides along `φ : X ⟶ Y`. -/
def wire {X Y : Box (Type w)} (φ : X ⟶ Y) {F₁ F₂ : DiscreteSystem X}
    (e : Iso F₁ F₂) : Iso (F₁.wire φ) (F₂.wire φ) where
  equiv := e.equiv
  readout_eq s := congrArg (voutp φ) (e.readout_eq s)
  update_eq y s := by
    let s' : F₁.State := s
    change F₂.update (vinp φ (y, F₂.readout (e.equiv s')), e.equiv s') =
      e.equiv (F₁.update (vinp φ (y, F₁.readout s'), s'))
    rw [e.readout_eq, e.update_eq]

/-- Isomorphism induced by parallel composition of two isomorphisms. -/
def par {X₁ X₂ : Box (Type w)} {F₁ G₁ : DiscreteSystem X₁} {F₂ G₂ : DiscreteSystem X₂}
    (e₁ : Iso F₁ G₁) (e₂ : Iso F₂ G₂) : Iso (F₁.par F₂) (G₁.par G₂) where
  equiv := e₁.equiv.prodCongr e₂.equiv
  readout_eq := fun ⟨s₁, s₂⟩ ↦
    congrArg (X₁.parOutEquiv X₂).symm (Prod.ext (e₁.readout_eq s₁) (e₂.readout_eq s₂))
  update_eq := fun a ⟨s₁, s₂⟩ ↦
    Prod.ext (e₁.update_eq (X₁.parInEquiv X₂ a).1 s₁) (e₂.update_eq (X₁.parInEquiv X₂ a).2 s₂)

@[simp]
lemma refl_equiv {X : Box (Type w)} (F : DiscreteSystem X) :
    (refl F).equiv = Equiv.refl F.State := by rfl

@[simp]
lemma symm_equiv {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} (e : Iso F₁ F₂) :
    e.symm.equiv = e.equiv.symm := by rfl

@[simp]
lemma trans_equiv {X : Box (Type w)} {F₁ F₂ F₃ : DiscreteSystem X}
    (e₁ : Iso F₁ F₂) (e₂ : Iso F₂ F₃) :
    (e₁.trans e₂).equiv = e₁.equiv.trans e₂.equiv := by
  rfl

@[simp]
lemma wire_equiv {X Y : Box (Type w)} (φ : X ⟶ Y) {F₁ F₂ : DiscreteSystem X} (e : Iso F₁ F₂) :
    (e.wire φ).equiv = e.equiv := by rfl

@[simp]
lemma par_equiv {X₁ X₂ : Box (Type w)} {F₁ G₁ : DiscreteSystem X₁} {F₂ G₂ : DiscreteSystem X₂}
    (e₁ : Iso F₁ G₁) (e₂ : Iso F₂ G₂) :
    (e₁.par e₂).equiv = e₁.equiv.prodCongr e₂.equiv := by
  rfl

/-- Bijection between `(a, b)`-steady-state sets induced by a discrete system isomorphism. -/
def steadyStateSetEquiv {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} (e : Iso F₁ F₂)
    (a : X.inVal) (b : X.outVal) :
    F₁.steadyStateSet a b ≃ F₂.steadyStateSet a b where
  toFun s :=
    ⟨e.equiv s.1, (e.readout_eq s.1).trans s.2.1,
      (e.update_eq a s.1).trans (congrArg e.equiv s.2.2)⟩
  invFun s :=
    ⟨e.equiv.symm s.1, (e.symm.readout_eq s.1).trans s.2.1,
      (e.symm.update_eq a s.1).trans (congrArg e.equiv.symm s.2.2)⟩
  left_inv s := Subtype.ext (e.equiv.symm_apply_apply s.1)
  right_inv s := Subtype.ext (e.equiv.apply_symm_apply s.1)

@[simp]
lemma steadyStateSetEquiv_apply {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} (e : Iso F₁ F₂)
    (a : X.inVal) (b : X.outVal) (s : F₁.steadyStateSet a b) :
    (e.steadyStateSetEquiv a b s).1 = e.equiv s.1 := by rfl

/-- Isomorphic discrete systems have equal steady-state counts for every input-output pair. -/
theorem steadyStateCount_eq {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} (e : Iso F₁ F₂)
    (a : X.inVal) (b : X.outVal) :
    F₁.steadyStateCount a b = F₂.steadyStateCount a b := by
  rw [steadyStateCount_eq_encard, steadyStateCount_eq_encard,
    ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_congr (e.steadyStateSetEquiv a b)

end Iso

/-- Associativity isomorphism `((F₁ ⊠ F₂) ⊠ F₃).wire (α_ X Y Z).hom ≅ F₁ ⊠ (F₂ ⊠ F₃)`. -/
def isoParAssoc {X Y Z : Box (Type w)}
    (F₁ : DiscreteSystem X) (F₂ : DiscreteSystem Y) (F₃ : DiscreteSystem Z) :
    Iso (((F₁.par F₂).par F₃).wire (α_ X Y Z).hom) (F₁.par (F₂.par F₃)) where
  equiv := Equiv.prodAssoc F₁.State F₂.State F₃.State
  readout_eq := fun ⟨⟨s₁, s₂⟩, s₃⟩ ↦
    (voutp_associator_hom (F₁.readout s₁) (F₂.readout s₂) (F₃.readout s₃)).symm
  update_eq := fun a ⟨⟨s₁, s₂⟩, s₃⟩ ↦ by
    obtain ⟨⟨ax, ayz⟩, rfl⟩ := (X.parInEquiv (Y.par Z)).symm.surjective a
    obtain ⟨⟨ay, az⟩, rfl⟩ := (Y.parInEquiv Z).symm.surjective ayz
    let s₁₂ : (F₁.par F₂).State := (s₁, s₂)
    let r : ((X.par Y).par Z).outVal := ((F₁.par F₂).par F₃).readout (s₁₂, s₃)
    have hvin := vinp_associator_hom_apply ax ay az r
    simp only [Box.monoidal_tensorObj] at hvin
    let a' := (X.parInEquiv (Y.par Z)).symm (ax, (Y.parInEquiv Z).symm (ay, az))
    change (F₁.update ((X.parInEquiv (Y.par Z) a').1, s₁),
        F₂.update ((Y.parInEquiv Z (X.parInEquiv (Y.par Z) a').2).1, s₂),
        F₃.update ((Y.parInEquiv Z (X.parInEquiv (Y.par Z) a').2).2, s₃)) =
      (F₁.update ((X.parInEquiv Y (((X.par Y).parInEquiv Z)
          (vinp (α_ X Y Z).hom (a', r))).1).1, s₁),
        F₂.update ((X.parInEquiv Y (((X.par Y).parInEquiv Z)
          (vinp (α_ X Y Z).hom (a', r))).1).2, s₂),
        F₃.update ((((X.par Y).parInEquiv Z)
          (vinp (α_ X Y Z).hom (a', r))).2, s₃))
    dsimp only [a']
    rw [hvin]
    simp only [Equiv.apply_symm_apply]

/-- Left unitor isomorphism `(unit ⊠ F).wire (λ_ X).hom ≅ F`. -/
def isoLeftUnit {X : Box (Type w)} (F : DiscreteSystem X) :
    Iso ((DiscreteSystem.unit.par F).wire (λ_ X).hom) F where
  equiv := Equiv.punitProd F.State
  readout_eq := fun ⟨u, s⟩ ↦ by
    change F.readout s = voutp (λ_ X).hom
      (((Box.closed (Type w)).parOutEquiv X).symm (DiscreteSystem.unit.readout u, F.readout s))
    have h : DiscreteSystem.unit.readout u = typeProdEmptyEquiv.symm (PUnit.unit : PUnit.{1}) :=
      closed_outVal_eq _ _
    rw [h]
    exact (voutp_leftUnitor_hom_apply (F.readout s)).symm
  update_eq := fun a ⟨u, s⟩ ↦ by
    have hvin : vinp (λ_ X).hom (a, (DiscreteSystem.unit.par F).readout (u, s)) =
        ((Box.closed (Type w)).parInEquiv X).symm
          (typeProdEmptyEquiv.symm (PUnit.unit : PUnit.{1}), a) :=
      vinp_leftUnitor_hom_apply a ((DiscreteSystem.unit.par F).readout (u, s))
    change F.update (a, s) =
      F.update ((((Box.closed (Type w)).parInEquiv X)
        (vinp (λ_ X).hom (a, (DiscreteSystem.unit.par F).readout (u, s)))).2, s)
    rw [hvin, Equiv.apply_symm_apply]

/-- Right unitor isomorphism `(F ⊠ unit).wire (ρ_ X).hom ≅ F`. -/
def isoRightUnit {X : Box (Type w)} (F : DiscreteSystem X) :
    Iso ((F.par DiscreteSystem.unit).wire (ρ_ X).hom) F where
  equiv := Equiv.prodPUnit F.State
  readout_eq := fun ⟨s, u⟩ ↦ by
    change F.readout s = voutp (ρ_ X).hom
      ((X.parOutEquiv (Box.closed (Type w))).symm (F.readout s, DiscreteSystem.unit.readout u))
    have h : DiscreteSystem.unit.readout u = typeProdEmptyEquiv.symm (PUnit.unit : PUnit.{1}) :=
      closed_outVal_eq _ _
    rw [h]
    exact (voutp_rightUnitor_hom_apply (F.readout s)).symm
  update_eq := fun a ⟨s, u⟩ ↦ by
    have hvin : vinp (ρ_ X).hom (a, (F.par DiscreteSystem.unit).readout (s, u)) =
        (X.parInEquiv (Box.closed (Type w))).symm
          (a, typeProdEmptyEquiv.symm (PUnit.unit : PUnit.{1})) :=
      vinp_rightUnitor_hom_apply a ((F.par DiscreteSystem.unit).readout (s, u))
    change F.update (a, s) =
      F.update (((X.parInEquiv (Box.closed (Type w)))
        (vinp (ρ_ X).hom (a, (F.par DiscreteSystem.unit).readout (s, u)))).1, s)
    rw [hvin, Equiv.apply_symm_apply]

/-- Braiding isomorphism `(F₁ ⊠ F₂).wire (β_ X Y).hom ≅ F₂ ⊠ F₁`. -/
def isoBraiding {X Y : Box (Type w)}
    (F₁ : DiscreteSystem X) (F₂ : DiscreteSystem Y) :
    Iso ((F₁.par F₂).wire (β_ X Y).hom) (F₂.par F₁) where
  equiv := Equiv.prodComm F₁.State F₂.State
  readout_eq := fun ⟨s₁, s₂⟩ ↦
    (voutp_braiding_hom_apply (F₁.readout s₁) (F₂.readout s₂)).symm
  update_eq := fun a ⟨s₁, s₂⟩ ↦ by
    obtain ⟨⟨ay, ax⟩, rfl⟩ := (Y.parInEquiv X).symm.surjective a
    have hvin := vinp_braiding_hom_apply ax ay ((F₁.par F₂).readout (s₁, s₂))
    let a' := (Y.parInEquiv X).symm (ay, ax)
    change (F₂.update ((Y.parInEquiv X a').1, s₂), F₁.update ((Y.parInEquiv X a').2, s₁)) =
      (F₂.update ((X.parInEquiv Y (vinp (β_ X Y).hom (a', (F₁.par F₂).readout (s₁, s₂)))).2, s₂),
        F₁.update ((X.parInEquiv Y (vinp (β_ X Y).hom (a', (F₁.par F₂).readout (s₁, s₂)))).1, s₁))
    dsimp only [a']
    rw [hvin]
    simp only [Equiv.apply_symm_apply]

/-- Setoid of isomorphism classes on `DiscreteSystem X`. -/
def isoSetoid (X : Box (Type w)) : Setoid (DiscreteSystem X) where
  r F₁ F₂ := Nonempty (Iso F₁ F₂)
  iseqv :=
    { refl := fun F ↦ ⟨Iso.refl F⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

end DiscreteSystem

/-! ### 6. Quotient by Isomorphism and Symmetric Monoidal Functor `DS` -/

/-- The type of isomorphism classes of open discrete dynamical systems on a `Type`-box `X`. -/
abbrev DSQuot (X : Box (Type w)) : Type (w + 1) :=
  Quotient (DiscreteSystem.isoSetoid X)

namespace DSQuot

/-- Canonical projection of a discrete system to its isomorphism class. -/
def mk {X : Box (Type w)} (F : DiscreteSystem X) : DSQuot X :=
  Quotient.mk (DiscreteSystem.isoSetoid X) F

/-- Equality in `DSQuot X` witnessed by a `DiscreteSystem.Iso`. -/
lemma sound {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} (e : DiscreteSystem.Iso F₁ F₂) :
    mk F₁ = mk F₂ :=
  Quotient.sound ⟨e⟩

/-- Induction principle for `DSQuot X`. -/
@[elab_as_elim]
private lemma ind {X : Box (Type w)} {motive : DSQuot X → Prop}
    (h : ∀ F, motive (mk F)) (q : DSQuot X) : motive q :=
  Quotient.ind h q

/-- Existence of a representative in `DSQuot`. -/
lemma exists_mk {X : Box (Type w)} (q : DSQuot X) : ∃ F, mk F = q :=
  ind (fun F ↦ ⟨F, rfl⟩) q


/-- Lift an isomorphism-invariant function on `DiscreteSystem X` to `DSQuot X`. -/
def lift {X : Box (Type w)} {α : Sort*} (f : DiscreteSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (DiscreteSystem.Iso F₁ F₂) → f F₁ = f F₂) :
    DSQuot X → α :=
  Quotient.lift f hf

@[simp]
lemma lift_mk {X : Box (Type w)} {α : Sort*} (f : DiscreteSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (DiscreteSystem.Iso F₁ F₂) → f F₁ = f F₂)
    (F : DiscreteSystem X) :
    lift f hf (mk F) = f F := by rfl

@[simp]
lemma mk_eq_iff {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} :
    mk F₁ = mk F₂ ↔ Nonempty (DiscreteSystem.Iso F₁ F₂) :=
  Quotient.eq (r := DiscreteSystem.isoSetoid X)

/-- The unit isomorphism class on the closed box `□`. -/
def unit : DSQuot (Box.closed (Type w)) :=
  mk DiscreteSystem.unit

/-- Wiring action `DS(φ) : DSQuot X → DSQuot Y` on isomorphism classes of discrete systems. -/
def wire {X Y : Box (Type w)} (φ : X ⟶ Y) : DSQuot X → DSQuot Y :=
  Quotient.map (DiscreteSystem.wire φ) fun _ _ ⟨e⟩ ↦ ⟨e.wire φ⟩

/-- Parallel composition `DSQuot X₁ → DSQuot X₂ → DSQuot (X₁ ⊞ X₂)` on isomorphism classes. -/
def par {X₁ X₂ : Box (Type w)} : DSQuot X₁ → DSQuot X₂ → DSQuot (X₁.par X₂) :=
  Quotient.map₂ DiscreteSystem.par fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨e₁.par e₂⟩

@[simp]
lemma wire_mk {X Y : Box (Type w)} (φ : X ⟶ Y) (F : DiscreteSystem X) :
    wire φ (mk F) = mk (F.wire φ) := by rfl

@[simp]
lemma par_mk {X₁ X₂ : Box (Type w)} (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂) :
    par (mk F₁) (mk F₂) = mk (F₁.par F₂) := by
  rfl

@[simp]
lemma wire_id {X : Box (Type w)} (q : DSQuot X) : wire (𝟙 X) q = q := by
  refine ind (fun F ↦ ?_) q
  simp

lemma wire_comp {X Y Z : Box (Type w)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (q : DSQuot X) :
    wire ψ (wire φ q) = wire (φ ≫ ψ) q := by
  refine ind (fun F ↦ ?_) q
  simp [DiscreteSystem.wire_comp]

lemma wire_par {X₁ Y₁ X₂ Y₂ : Box (Type w)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (q₁ : DSQuot X₁) (q₂ : DSQuot X₂) :
    wire (WiringDiagram.par φ₁ φ₂) (par q₁ q₂) = par (wire φ₁ q₁) (wire φ₂ q₂) := by
  refine ind (fun F₁ ↦ ind (fun F₂ ↦ ?_) q₂) q₁
  simp [DiscreteSystem.wire_par]

/-- Steady-state count descended to isomorphism classes of discrete systems. -/
noncomputable def steadyStateCount {X : Box (Type w)} (q : DSQuot X)
    (a : X.inVal) (b : X.outVal) : ℕ∞ :=
  lift (fun F ↦ F.steadyStateCount a b) (fun _ _ ⟨e⟩ ↦ e.steadyStateCount_eq a b) q

@[simp]
lemma steadyStateCount_mk {X : Box (Type w)} (F : DiscreteSystem X)
    (a : X.inVal) (b : X.outVal) :
    (mk F).steadyStateCount a b = F.steadyStateCount a b := by rfl

end DSQuot

/-- The functor `DS : Box (Type w) ⥤ Type (w + 1)` sending each `Type`-box to its isomorphism
classes of open discrete dynamical systems and each wiring diagram to its wiring action
(Theorem 4.12). -/
@[expose] def DSFunctor : Box (Type w) ⥤ Type (w + 1) where
  obj := DSQuot
  map φ := ↾DSQuot.wire φ
  map_id X := by
    ext q
    exact DSQuot.wire_id q
  map_comp φ ψ := by
    ext q
    exact (DSQuot.wire_comp φ ψ q).symm

@[simp]
lemma DSFunctor_obj (X : Box (Type w)) : (DSFunctor.{w}).obj X = DSQuot X := by rfl

@[simp]
lemma DSFunctor_map {X Y : Box (Type w)} (φ : X ⟶ Y) :
    (DSFunctor.{w}).map φ = ↾DSQuot.wire φ := by
  rfl

/-- Lax monoidal structure on `DSFunctor` given by `DSQuot.unit` and parallel composition
`DSQuot.par` (Theorem 4.12). -/
instance instLaxMonoidalDSFunctor : (DSFunctor.{w}).LaxMonoidal where
  ε := ↾fun _ : PUnit.{w + 2} ↦ DSQuot.unit
  μ X Y := ↾fun p : DSQuot X × DSQuot Y ↦ DSQuot.par p.1 p.2
  μ_natural_left {X Y} φ X' := by
    ext ⟨q₁, q₂⟩
    exact ((DSQuot.wire_par φ (𝟙 X') q₁ q₂).trans
      (congrArg (DSQuot.par (DSQuot.wire φ q₁)) (DSQuot.wire_id q₂))).symm
  μ_natural_right {X' Y} Z φ := by
    ext ⟨q₁, q₂⟩
    exact ((DSQuot.wire_par (𝟙 Z) φ q₁ q₂).trans
      (congrArg (fun x ↦ DSQuot.par x (DSQuot.wire φ q₂)) (DSQuot.wire_id q₁))).symm
  associativity X Y Z := by
    ext ⟨⟨q₁, q₂⟩, q₃⟩
    refine DSQuot.ind (fun F₁ ↦ DSQuot.ind (fun F₂ ↦ DSQuot.ind (fun F₃ ↦ ?_) q₃) q₂) q₁
    exact DSQuot.sound (DiscreteSystem.isoParAssoc F₁ F₂ F₃)
  left_unitality X := by
    ext ⟨_, q⟩
    refine DSQuot.ind (fun F ↦ ?_) q
    exact (DSQuot.sound (DiscreteSystem.isoLeftUnit F)).symm
  right_unitality X := by
    ext ⟨q, _⟩
    refine DSQuot.ind (fun F ↦ ?_) q
    exact (DSQuot.sound (DiscreteSystem.isoRightUnit F)).symm

/-- Lax braided (symmetric monoidal) structure on `DSFunctor`
(Theorem 4.12). -/
instance instLaxBraidedDSFunctor : (DSFunctor.{w}).LaxBraided where
  braided X Y := by
    ext ⟨q₁, q₂⟩
    refine DSQuot.ind (fun F₁ ↦ DSQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    exact DSQuot.sound (DiscreteSystem.isoBraiding F₁ F₂)

@[simp]
lemma laxMonoidal_DSFunctor_ε :
    Functor.LaxMonoidal.ε DSFunctor.{w} = ↾fun _ : PUnit.{w + 2} ↦ DSQuot.unit := by
  rfl

@[simp]
lemma laxMonoidal_DSFunctor_μ (X Y : Box (Type w)) :
    Functor.LaxMonoidal.μ DSFunctor.{w} X Y =
      ↾fun p : DSQuot X × DSQuot Y ↦ DSQuot.par p.1 p.2 := by
  rfl

lemma DSFunctor.ε_apply (u : PUnit.{w + 2}) :
    Functor.LaxMonoidal.ε DSFunctor.{w} u = DSQuot.unit := by
  rfl

lemma DSFunctor.μ_apply (X Y : Box (Type w)) (p : DSQuot X × DSQuot Y) :
    Functor.LaxMonoidal.μ DSFunctor.{w} X Y p = DSQuot.par p.1 p.2 := by
  rfl

end Papers.arxiv_1512_00802
