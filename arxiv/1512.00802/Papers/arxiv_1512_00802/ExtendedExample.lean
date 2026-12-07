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

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_1512_00802.SetMatrices

/-!
# Extended Example: Eight Coupled Boolean Discrete Dynamical Systems

Formalizes Section 4.5 (`DS--Invariant.tex:2555-2757`) of David I. Spivak, *The steady states of
coupled dynamical systems compose according to matrix arithmetic* (`arXiv:1512.00802v2`), proved
under standard Lean axioms:

1. **Component systems** (`WState`, `XState`, `YState`, `boxW`, `boxX`, `boxY`, `boxZ`, `sysW`,
   `sysX`, `sysY`): the three Boolean discrete dynamical systems `w ∈ DS(W)`, `x ∈ DS(X)`, and
   `y ∈ DS(Y)` together with their exact steady-state matrices `StstS(w)`, `StstS(x)`, `StstS(y)`.
2. **Eight-box wiring diagram and factorization** (`serialBoxWD`, `serialX6WD`, `serialWXYWD`,
   `serialWD`, `feedbackWD`, `extendedWD`, `extendedWD_eq_serialWD_comp_feedbackWD`): the wiring
   diagram `φ : W ⊞ X ⊞ X ⊞ X ⊞ X ⊞ X ⊞ X ⊞ Y ⟶ Z` with feedback from `Y`'s second output port
   to `W`'s second input port, its factorization into serial composition followed by feedback trace,
   the composite 5832-state system `sysZ`, and functoriality via `ststSetDS`.
3. **Matrix calculations** (`steadyStateSet_sysX6_*`, `steadyStateSet_sysWX6Y_*`,
   `steadyStateSet_sysZ_*`, `steadyStateCount_sysZ_*`): exact steady-state sets and counts for
   `x^6`, `w x^6 y`, and `z`.
4. **Direct verification and source notes** (`sysZ_readout_mkZ`, `sysZ_update_mkZ`,
   `mem_steadyStateSet_sysZ_a111123p`, `mem_steadyStateSet_sysZ_a111233p`,
   `mem_steadyStateSet_sysZ_b333333r_TF`, `not_mem_steadyStateSet_sysZ_a111223p`): layer-by-layer
   dynamics of `sysZ`, positive steady-state verifications, and disproof of `'a111223p'`.

## Main declarations

- `Papers.arxiv_1512_00802.WState`, `Papers.arxiv_1512_00802.XState`,
  `Papers.arxiv_1512_00802.YState`
- `Papers.arxiv_1512_00802.boxW`, `Papers.arxiv_1512_00802.boxX`,
  `Papers.arxiv_1512_00802.boxY`, `Papers.arxiv_1512_00802.boxWXY`,
  `Papers.arxiv_1512_00802.boxZ`
- `Papers.arxiv_1512_00802.sysW`, `Papers.arxiv_1512_00802.sysX`,
  `Papers.arxiv_1512_00802.sysY`, `Papers.arxiv_1512_00802.sysX6`,
  `Papers.arxiv_1512_00802.sysWX6Y`, `Papers.arxiv_1512_00802.sysZ`
- `Papers.arxiv_1512_00802.serialBoxWD`, `Papers.arxiv_1512_00802.serialWD`,
  `Papers.arxiv_1512_00802.feedbackWD`, `Papers.arxiv_1512_00802.extendedWD`
- `Papers.arxiv_1512_00802.extendedWD_eq_serialWD_comp_feedbackWD`,
  `Papers.arxiv_1512_00802.card_sysZ_state`,
  `Papers.arxiv_1512_00802.ststSetDS_sysZ_eq_wire_feedback`
- `Papers.arxiv_1512_00802.steadyStateSet_sysZ_TT`,
  `Papers.arxiv_1512_00802.steadyStateSet_sysZ_TF`,
  `Papers.arxiv_1512_00802.steadyStateSet_sysZ_FT`,
  `Papers.arxiv_1512_00802.steadyStateSet_sysZ_FF`
- `Papers.arxiv_1512_00802.not_mem_steadyStateSet_sysZ_a111223p`

## Source correspondence

- Eq. (30) (`DS--Invariant.tex:2558-2581`): `boxW`, `boxX`, `boxY`,
  `boxZ`, `extendedWD`, `serialWD`, `feedbackWD`, `extendedWD_eq_serialWD_comp_feedbackWD`.
- Component transition diagrams and matrices (`DS--Invariant.tex:2582-2685`): `WState`, `XState`,
  `YState`, `sysW`, `sysX`, `sysY`, `card_sysZ_state`, `steadyStateSet_sysW`,
  `steadyStateSet_sysX`, `steadyStateSet_sysY`.
- Matrix calculations (`DS--Invariant.tex:2692-2746`): `steadyStateSet_sysX6_*`,
  `steadyStateSet_sysWX6Y_*`, `steadyStateSet_sysZ_*`, `ststSetDS_sysZ_eq_wire_feedback`.
- Layer-by-layer interpretation (`DS--Invariant.tex:2749-2753`): `sysZ_readout_mkZ`,
  `sysZ_update_mkZ`, `mem_steadyStateSet_sysZ_a111123p`, `mem_steadyStateSet_sysZ_a111233p`,
  `mem_steadyStateSet_sysZ_b333333r_TF`, `not_mem_steadyStateSet_sysZ_a111223p`.

## Formalization notes

In `arXiv:1512.00802v2` (`DS--Invariant.tex`), Section 4.5 contains three minor typographical
discrepancies: (1) L2698 prints `{3333333}` (7 digits) instead of `{333333}`
(`steadyStateSet_sysX6_FF`); (2) L2735 prints header `StstS(x)=` instead of `StstS(z)=`;
(3) L2749 cites `'a111223p'` as a steady state of `z` on input `T`, whereas the 4th `x`-layer in
state `2` outputs `F`, driving the 5th `x`-layer from `2` to `3` (`sysZ_update_a111223p`,
`not_mem_steadyStateSet_sysZ_a111223p`).
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory

universe w

/-! ### 1. Boolean Boxes and General Serial / Feedback Wiring Diagrams -/

/-- A single `Bool`-typed port. -/
abbrev oneBool : TypedFinSet Type := TypedFinSet.ofSingle Bool

/-- Two `Bool`-typed ports (`inlPort` is the top/first port, `inrPort` is the bottom/second). -/
abbrev twoBool : TypedFinSet Type := oneBool.sum oneBool

/-- Box `W` (2 `Bool` inputs, 1 `Bool` output). -/
abbrev boxW : Box Type := ⟨twoBool, oneBool⟩

/-- Box `X` (1 `Bool` input, 1 `Bool` output). -/
abbrev boxX : Box Type := Box.ofSingle Bool Bool

/-- Box `Y` (1 `Bool` input, 2 `Bool` outputs). -/
abbrev boxY : Box Type := ⟨oneBool, twoBool⟩

/-- Intermediate serial box `W X^6 Y` (2 `Bool` inputs, 2 `Bool` outputs). -/
abbrev boxWXY : Box Type := ⟨twoBool, twoBool⟩

/-- Outer box `Z` (1 `Bool` input, 1 `Bool` output). -/
abbrev boxZ : Box Type := Box.ofSingle Bool Bool

/-- Canonical value of `TypeProd oneBool` from a `Bool`. -/
def singleBoolVal (b : Bool) : TypeProd oneBool := (typeProdSingleEquiv Bool).symm b

/-- Canonical equivalence `TypeProd twoBool ≃ Bool × Bool`. -/
def pairBoolEquiv : TypeProd twoBool ≃ Bool × Bool :=
  (typeProdSumEquiv oneBool oneBool).trans
    (Equiv.prodCongr (typeProdSingleEquiv Bool) (typeProdSingleEquiv Bool))

/-- Canonical value of `TypeProd twoBool` from a pair of `Bool`s. -/
def pairBoolVal (b₁ b₂ : Bool) : TypeProd twoBool := pairBoolEquiv.symm (b₁, b₂)

lemma typeProdSingleEquiv_singleBoolVal (b : Bool) :
    typeProdSingleEquiv Bool (singleBoolVal b) = b :=
  (typeProdSingleEquiv Bool).apply_symm_apply b

lemma singleBoolVal_typeProdSingleEquiv (x : TypeProd oneBool) :
    singleBoolVal (typeProdSingleEquiv Bool x) = x :=
  (typeProdSingleEquiv Bool).symm_apply_apply x

@[simp] lemma singleBoolVal_inj {b₁ b₂ : Bool} : singleBoolVal b₁ = singleBoolVal b₂ ↔ b₁ = b₂ :=
  (typeProdSingleEquiv Bool).symm.injective.eq_iff

@[simp] lemma pairBoolEquiv_pairBoolVal (b₁ b₂ : Bool) :
    pairBoolEquiv (pairBoolVal b₁ b₂) = (b₁, b₂) :=
  pairBoolEquiv.apply_symm_apply (b₁, b₂)

@[simp] lemma pairBoolVal_pairBoolEquiv (x : TypeProd twoBool) :
    pairBoolVal (pairBoolEquiv x).1 (pairBoolEquiv x).2 = x :=
  pairBoolEquiv.symm_apply_apply x

@[simp] lemma pairBoolVal_inj {a₁ a₂ b₁ b₂ : Bool} :
    pairBoolVal a₁ a₂ = pairBoolVal b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨fun h ↦ by have h' := congrArg pairBoolEquiv h; simpa using h',
   fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

@[simp] lemma singleBoolVal_apply (b : Bool) (p : oneBool.ports) :
    singleBoolVal b p = b :=
  typeProdSingleEquiv_symm_apply Bool b p

@[simp] lemma pairBoolVal_inlPort (b₁ b₂ : Bool) (p : oneBool.ports) :
    pairBoolVal b₁ b₂ (TypedFinSet.inlPort p) = b₁ := by
  change (typeProdSumEquiv oneBool oneBool).symm
    ((typeProdSingleEquiv Bool).symm b₁, (typeProdSingleEquiv Bool).symm b₂)
    (TypedFinSet.inlPort p) = b₁
  rw [typeProdSumEquiv_symm_inlPort, typeProdSingleEquiv_symm_apply]

@[simp] lemma pairBoolVal_inrPort (b₁ b₂ : Bool) (p : oneBool.ports) :
    pairBoolVal b₁ b₂ (TypedFinSet.inrPort p) = b₂ := by
  change (typeProdSumEquiv oneBool oneBool).symm
    ((typeProdSingleEquiv Bool).symm b₁, (typeProdSingleEquiv Bool).symm b₂)
    (TypedFinSet.inrPort p) = b₂
  rw [typeProdSumEquiv_symm_inrPort, typeProdSingleEquiv_symm_apply]

private lemma mem_steadyStateSet_of_eq {X : Box (Type w)} {F G : DiscreteSystem X}
    (h : F = G) (a : X.inVal) (b : X.outVal) (s : F.State) (t : G.State) (hst : HEq s t) :
    s ∈ F.steadyStateSet a b ↔ t ∈ G.steadyStateSet a b := by
  subst h; cases eq_of_heq hst; rfl

private lemma readout_apply_of_eq {X : Box (Type w)} {F G : DiscreteSystem X}
    (h : F = G) (s : F.State) (t : G.State) (hst : HEq s t) :
    F.readout s = G.readout t := by
  subst h; cases eq_of_heq hst; rfl

private lemma update_apply_of_eq {X : Box (Type w)} {F G : DiscreteSystem X}
    (h : F = G) (a : X.inVal) (s : F.State) (t : G.State) (hst : HEq s t) :
    HEq (F.update (a, s)) (G.update (a, t)) := by
  subst h; cases eq_of_heq hst; rfl

/-- General serial composition wiring diagram `(A, B) ⊞ (B, C) ⟶ (A, C)` connecting the output
ports `B` of the left box to the input ports `B` of the right box. -/
def serialBoxWD (A B C : TypedFinSet (Type w)) :
    (Box.mk A B).par (Box.mk B C) ⟶ Box.mk A C :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch
        (fun a ↦ TypedFinSet.inlPort a)
        (fun b ↦ TypedFinSet.inrPort (TypedFinSet.inlPort b)))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))
    (TypedFinSetHom.of (fun c ↦ TypedFinSet.inrPort c) (fun _ ↦ rfl))

lemma vinp_serialBoxWD {A B C : TypedFinSet (Type w)}
    (a : TypeProd A) (x : ((Box.mk A B).par (Box.mk B C)).outVal) :
    (Box.mk A B).parInEquiv (Box.mk B C) (vinp (serialBoxWD A B C) (a, x)) =
      (a, ((Box.mk A B).parOutEquiv (Box.mk B C) x).1) := by
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · rw [Box.parInEquiv_apply_fst]
    exact vinp_apply_inlPort (serialBoxWD A B C) a x (TypedFinSet.inlPort p) (q := p)
      (by simp [serialBoxWD]) rfl
  · rw [Box.parInEquiv_apply_snd]
    have h := vinp_apply_inrPort (serialBoxWD A B C) a x (TypedFinSet.inrPort p)
      (q := TypedFinSet.inlPort p) (by simp [serialBoxWD]) rfl
    exact h.trans (by rw [Box.parOutEquiv_apply_fst]; rfl)

lemma voutp_serialBoxWD {A B C : TypedFinSet (Type w)}
    (x : ((Box.mk A B).par (Box.mk B C)).outVal) :
    voutp (serialBoxWD A B C) x = ((Box.mk A B).parOutEquiv (Box.mk B C) x).2 := by
  funext p
  have h := voutp_apply_of_eq (serialBoxWD A B C) x p (q := TypedFinSet.inrPort p)
    (by dsimp only [serialBoxWD]; rw [WiringDiagram.outHom_mkHom]
        exact TypedFinSetHom.of_apply _ _ p) rfl
  exact h.trans (by rw [Box.parOutEquiv_apply_snd]; rfl)

private lemma wire_serialBoxWD_readout {A B C : TypedFinSet (Type w)}
    (F : DiscreteSystem ⟨A, B⟩) (G : DiscreteSystem ⟨B, C⟩) (s₁ : F.State) (s₂ : G.State) :
    ((F.par G).wire (serialBoxWD A B C)).readout (s₁, s₂) = G.readout s₂ :=
  (voutp_serialBoxWD ((F.par G).readout (s₁, s₂))).trans
    (congrArg Prod.snd (((Box.mk A B).parOutEquiv (Box.mk B C)).apply_symm_apply
      (F.readout s₁, G.readout s₂)))

private lemma wire_serialBoxWD_update {A B C : TypedFinSet (Type w)}
    (F : DiscreteSystem ⟨A, B⟩) (G : DiscreteSystem ⟨B, C⟩)
    (a : TypeProd A) (s₁ : F.State) (s₂ : G.State) :
    ((F.par G).wire (serialBoxWD A B C)).update (a, (s₁, s₂)) =
      (F.update (a, s₁), G.update (F.readout s₁, s₂)) := by
  have hin : ((Box.mk A B).parInEquiv (Box.mk B C))
      (vinp (serialBoxWD A B C) (a, (F.par G).readout (s₁, s₂))) = (a, F.readout s₁) :=
    (vinp_serialBoxWD a ((F.par G).readout (s₁, s₂))).trans
      (Prod.ext rfl (congrArg Prod.fst
        (((Box.mk A B).parOutEquiv (Box.mk B C)).apply_symm_apply
          (F.readout s₁, G.readout s₂))))
  exact Prod.ext (congrArg (fun x ↦ F.update (x, s₁)) (congrArg Prod.fst hin))
    (congrArg (fun x ↦ G.update (x, s₂)) (congrArg Prod.snd hin))

/-- Steady-state characterization of serial composition along `serialBoxWD`. -/
theorem mem_steadyStateSet_wire_serialBoxWD {A B C : TypedFinSet (Type w)}
    (F : DiscreteSystem ⟨A, B⟩) (G : DiscreteSystem ⟨B, C⟩)
    (a : TypeProd A) (c : TypeProd C) (s₁ : F.State) (s₂ : G.State) :
    (s₁, s₂) ∈ (((F.par G).wire (serialBoxWD A B C)).steadyStateSet a c : Set (F.State × G.State)) ↔
      ∃ b : TypeProd B, s₁ ∈ F.steadyStateSet a b ∧ s₂ ∈ G.steadyStateSet b c := by
  have hmem : (s₁, s₂) ∈ ((F.par G).wire (serialBoxWD A B C)).steadyStateSet a c ↔
      G.readout s₂ = c ∧ (F.update (a, s₁), G.update (F.readout s₁, s₂)) = (s₁, s₂) :=
    (DiscreteSystem.mem_steadyStateSet ((F.par G).wire (serialBoxWD A B C)) a c (s₁, s₂)).trans
      (and_congr (Eq.congr_left (wire_serialBoxWD_readout F G s₁ s₂))
        (Eq.congr_left (wire_serialBoxWD_update F G a s₁ s₂)))
  refine hmem.trans ?_
  simp only [Prod.mk.injEq, DiscreteSystem.mem_steadyStateSet]
  exact ⟨fun ⟨hr₂, hu₁, hu₂⟩ ↦ ⟨F.readout s₁, ⟨rfl, hu₁⟩, ⟨hr₂, hu₂⟩⟩,
    fun ⟨_, ⟨h, hu₁⟩, ⟨hr₂, hu₂⟩⟩ ↦ ⟨hr₂, hu₁, h ▸ hu₂⟩⟩

/-- Boolean specialization of `mem_steadyStateSet_wire_serialBoxWD` for a single `Bool` wire. -/
theorem mem_steadyStateSet_wire_serialBoxWD_bool {A C : TypedFinSet Type}
    (F : DiscreteSystem ⟨A, oneBool⟩) (G : DiscreteSystem ⟨oneBool, C⟩)
    (a : TypeProd A) (c : TypeProd C) (s₁ : F.State) (s₂ : G.State) :
    (s₁, s₂) ∈
        (((F.par G).wire (serialBoxWD A oneBool C)).steadyStateSet a c : Set (F.State × G.State)) ↔
      ∃ b : Bool,
        s₁ ∈ F.steadyStateSet a (singleBoolVal b) ∧
          s₂ ∈ G.steadyStateSet (singleBoolVal b) c := by
  refine (mem_steadyStateSet_wire_serialBoxWD F G a c s₁ s₂).trans ?_
  exact ⟨fun ⟨b, h₁, h₂⟩ ↦ ⟨typeProdSingleEquiv Bool b,
      by rwa [singleBoolVal_typeProdSingleEquiv], by rwa [singleBoolVal_typeProdSingleEquiv]⟩,
    fun ⟨b, h₁, h₂⟩ ↦ ⟨singleBoolVal b, h₁, h₂⟩⟩

/-- Feedback trace wiring diagram `boxWXY ⟶ boxZ` feeding the second output port back to the
second input port while exposing the first input and first output ports as `boxZ`. -/
def feedbackWD : boxWXY ⟶ boxZ :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch
        (fun p ↦ TypedFinSet.inlPort p)
        (fun p ↦ TypedFinSet.inrPort (TypedFinSet.inrPort p)))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))
    (TypedFinSetHom.of (fun p ↦ TypedFinSet.inlPort p) (fun _ ↦ rfl))

lemma vinp_feedbackWD (a y₁ y₂ : Bool) :
    vinp feedbackWD (singleBoolVal a, pairBoolVal y₁ y₂) = pairBoolVal a y₂ := by
  funext p
  refine TypedFinSet.sumCases (motive := fun p ↦
    vinp feedbackWD (singleBoolVal a, pairBoolVal y₁ y₂) p = pairBoolVal a y₂ p) ?_ ?_ p
  · intro u
    have h := vinp_apply_inlPort feedbackWD (singleBoolVal a) (pairBoolVal y₁ y₂)
      (TypedFinSet.inlPort u) (q := u) (by simp [feedbackWD]) rfl
    exact h.trans ((cast_eq _ _).trans
      ((singleBoolVal_apply a u).trans (pairBoolVal_inlPort a y₂ u).symm))
  · intro u
    have h := vinp_apply_inrPort feedbackWD (singleBoolVal a) (pairBoolVal y₁ y₂)
      (TypedFinSet.inrPort u) (q := TypedFinSet.inrPort u) (by simp [feedbackWD]) rfl
    exact h.trans ((cast_eq _ _).trans
      ((pairBoolVal_inrPort y₁ y₂ u).trans (pairBoolVal_inrPort a y₂ u).symm))

lemma voutp_feedbackWD (y₁ y₂ : Bool) :
    voutp feedbackWD (pairBoolVal y₁ y₂) = singleBoolVal y₁ := by
  funext u
  have h := voutp_apply_of_eq feedbackWD (pairBoolVal y₁ y₂) u (q := TypedFinSet.inlPort u)
    (by
      dsimp only [feedbackWD]; rw [WiringDiagram.outHom_mkHom]; exact TypedFinSetHom.of_apply _ _ u)
    rfl
  exact h.trans ((cast_eq _ _).trans
    ((pairBoolVal_inlPort y₁ y₂ u).trans (singleBoolVal_apply y₁ u).symm))

/-- Steady-state characterization of `feedbackWD`. -/
theorem mem_steadyStateSet_wire_feedbackWD (H : DiscreteSystem boxWXY)
    (a b : Bool) (s : H.State) :
    s ∈ ((H.wire feedbackWD).steadyStateSet (singleBoolVal a) (singleBoolVal b) : Set H.State) ↔
      ∃ k : Bool, s ∈ H.steadyStateSet (pairBoolVal a k) (pairBoolVal b k) := by
  refine (DiscreteSystem.mem_steadyStateSet (H.wire feedbackWD)
    (singleBoolVal a) (singleBoolVal b) s).trans ?_
  have hr : (H.wire feedbackWD).readout s = voutp feedbackWD (H.readout s) := rfl
  have hu : (H.wire feedbackWD).update (singleBoolVal a, s) =
      H.update (vinp feedbackWD (singleBoolVal a, H.readout s), s) := rfl
  rw [hr, hu]
  obtain ⟨⟨y₁, y₂⟩, hy⟩ : ∃ p : Bool × Bool, H.readout s = pairBoolVal p.1 p.2 :=
    ⟨pairBoolEquiv (H.readout s), (pairBoolVal_pairBoolEquiv (H.readout s)).symm⟩
  rw [hy, voutp_feedbackWD, vinp_feedbackWD, singleBoolVal_inj]
  constructor
  · rintro ⟨rfl, hu'⟩
    exact ⟨y₂, (DiscreteSystem.mem_steadyStateSet H _ _ s).mpr ⟨hy, hu'⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hrk, huk⟩ := (DiscreteSystem.mem_steadyStateSet H _ _ s).mp hk
    rw [hy] at hrk
    obtain ⟨rfl, rfl⟩ := pairBoolVal_inj.mp hrk
    exact ⟨rfl, huk⟩

/-! ### 2. Component Discrete Dynamical Systems (`sysW`, `sysX`, `sysY`) -/

/-- State set `{a, b}` of `w ∈ DS(W)`. -/
inductive WState : Type | a | b deriving DecidableEq, Repr

/-- `Fintype` instance for `WState`. -/
instance instFintypeWState : Fintype WState where
  elems := {.a, .b}
  complete := fun x ↦ by cases x <;> simp

@[simp] lemma card_WState : Fintype.card WState = 2 := by decide

/-- State set `{1, 2, 3}` of `x ∈ DS(X)`. -/
inductive XState : Type | s1 | s2 | s3 deriving DecidableEq, Repr

/-- `Fintype` instance for `XState`. -/
instance instFintypeXState : Fintype XState where
  elems := {.s1, .s2, .s3}
  complete := fun x ↦ by cases x <;> simp

@[simp] lemma card_XState : Fintype.card XState = 3 := by decide

/-- State set `{p, q, r, s}` of `y ∈ DS(Y)`. -/
inductive YState : Type | p | q | r | s deriving DecidableEq, Repr

/-- `Fintype` instance for `YState`. -/
instance instFintypeYState : Fintype YState where
  elems := {.p, .q, .r, .s}
  complete := fun x ↦ by cases x <;> simp

@[simp] lemma card_YState : Fintype.card YState = 4 := by decide

/-- Readout of `w ∈ DS(W)` (`DS--Invariant.tex:2595-2601`). -/
def wReadout : WState → Bool | .a => true | .b => false

/-- Update of `w ∈ DS(W)` (`DS--Invariant.tex:2595-2601`). -/
def wUpdate : Bool × Bool → WState → WState
  | (true, _), .a => .a | (false, _), .a => .b
  | (_, true), .b => .b | (_, false), .b => .a

/-- The discrete dynamical system `w ∈ DS(W)`. -/
@[expose] def sysW : DiscreteSystem boxW where
  State := WState
  readout st := singleBoolVal (wReadout st)
  update p := wUpdate (pairBoolEquiv p.1) p.2

/-- Readout of `x ∈ DS(X)` (`DS--Invariant.tex:2615-2624`). -/
def xReadout : XState → Bool | .s1 => true | .s2 => false | .s3 => false

/-- Update of `x ∈ DS(X)` (`DS--Invariant.tex:2615-2624`). -/
def xUpdate : Bool → XState → XState
  | true, .s1 => .s1 | false, .s1 => .s2
  | true, .s2 => .s2 | false, .s2 => .s3
  | true, .s3 => .s1 | false, .s3 => .s3

/-- The discrete dynamical system `x ∈ DS(X)`. -/
@[expose] def sysX : DiscreteSystem boxX :=
  DiscreteSystem.ofSingle XState xReadout (fun p ↦ xUpdate p.1 p.2)

/-- Readout of `y ∈ DS(Y)` (`DS--Invariant.tex:2638-2649`). -/
def yReadout : YState → Bool × Bool
  | .p => (true, true) | .q => (true, false) | .r => (false, true) | .s => (false, false)

/-- Update of `y ∈ DS(Y)` (`DS--Invariant.tex:2638-2649`). -/
def yUpdate : Bool → YState → YState
  | _, .p => .p | true, .q => .q | false, .q => .p
  | true, .r => .q | false, .r => .r | true, .s => .p | false, .s => .r

/-- The discrete dynamical system `y ∈ DS(Y)`. -/
@[expose] def sysY : DiscreteSystem boxY where
  State := YState
  readout st := pairBoolVal (yReadout st).1 (yReadout st).2
  update p := yUpdate (typeProdSingleEquiv Bool p.1) p.2

lemma mem_steadyStateSet_sysW (i₁ i₂ j : Bool) (w : WState) :
    w ∈ (sysW.steadyStateSet (pairBoolVal i₁ i₂) (singleBoolVal j) : Set WState) ↔
      wReadout w = j ∧ wUpdate (i₁, i₂) w = w := by
  refine (DiscreteSystem.mem_steadyStateSet sysW (pairBoolVal i₁ i₂) (singleBoolVal j) w).trans ?_
  change singleBoolVal (wReadout w) = singleBoolVal j ∧
    wUpdate (pairBoolEquiv (pairBoolVal i₁ i₂)) w = w ↔ _
  simp

lemma mem_steadyStateSet_sysX (i j : Bool) (x : XState) :
    x ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal j) : Set XState) ↔
      xReadout x = j ∧ xUpdate i x = x := by
  refine (DiscreteSystem.mem_steadyStateSet_ofSingle XState xReadout (fun p ↦ xUpdate p.1 p.2)
    (singleBoolVal i) (singleBoolVal j) x).trans ?_
  simp

lemma mem_steadyStateSet_sysY (i j₁ j₂ : Bool) (y : YState) :
    y ∈ (sysY.steadyStateSet (singleBoolVal i) (pairBoolVal j₁ j₂) : Set YState) ↔
      yReadout y = (j₁, j₂) ∧ yUpdate i y = y := by
  refine (DiscreteSystem.mem_steadyStateSet sysY (singleBoolVal i) (pairBoolVal j₁ j₂) y).trans ?_
  change pairBoolVal (yReadout y).1 (yReadout y).2 = pairBoolVal j₁ j₂ ∧
    yUpdate (typeProdSingleEquiv Bool (singleBoolVal i)) y = y ↔ _
  simp [Prod.ext_iff]

private lemma steadyStateSet_sysW_eq (i₁ i₂ j : Bool) (t : Set WState)
    (h : ∀ w : WState, (wReadout w = j ∧ wUpdate (i₁, i₂) w = w) ↔ w ∈ t) :
    (sysW.steadyStateSet (pairBoolVal i₁ i₂) (singleBoolVal j) : Set WState) = t := by
  ext w; exact (mem_steadyStateSet_sysW i₁ i₂ j w).trans (h w)

/-- Exact steady-state matrix `StstS(w)` (`DS--Invariant.tex:2657-2666`). -/
theorem steadyStateSet_sysW :
    (sysW.steadyStateSet (pairBoolVal true true) (singleBoolVal true) : Set WState) = {.a} ∧
    (sysW.steadyStateSet (pairBoolVal true true) (singleBoolVal false) : Set WState) = {.b} ∧
    (sysW.steadyStateSet (pairBoolVal true false) (singleBoolVal true) : Set WState) = {.a} ∧
    (sysW.steadyStateSet (pairBoolVal true false) (singleBoolVal false) : Set WState) = ∅ ∧
    (sysW.steadyStateSet (pairBoolVal false true) (singleBoolVal true) : Set WState) = ∅ ∧
    (sysW.steadyStateSet (pairBoolVal false true) (singleBoolVal false) : Set WState) = {.b} ∧
    (sysW.steadyStateSet (pairBoolVal false false) (singleBoolVal true) : Set WState) = ∅ ∧
    (sysW.steadyStateSet (pairBoolVal false false) (singleBoolVal false) : Set WState) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine steadyStateSet_sysW_eq _ _ _ _ fun w ↦ ?_
    cases w <;>
      (repeat erw [Set.mem_singleton_iff]
       repeat erw [Set.mem_empty_iff_false]
       simp [wReadout, wUpdate])

private lemma steadyStateSet_sysX_eq (i j : Bool) (t : Set XState)
    (h : ∀ x : XState, (xReadout x = j ∧ xUpdate i x = x) ↔ x ∈ t) :
    (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal j) : Set XState) = t := by
  ext x; exact (mem_steadyStateSet_sysX i j x).trans (h x)

/-- Exact steady-state matrix `StstS(x)` (`DS--Invariant.tex:2668-2675`). -/
theorem steadyStateSet_sysX :
    (sysX.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set XState) = {.s1} ∧
    (sysX.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set XState) = {.s2} ∧
    (sysX.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set XState) = ∅ ∧
    (sysX.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set XState) = {.s3} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine steadyStateSet_sysX_eq _ _ _ fun x ↦ ?_
    cases x <;>
      (repeat erw [Set.mem_singleton_iff]
       repeat erw [Set.mem_empty_iff_false]
       simp [xReadout, xUpdate])

private lemma steadyStateSet_sysY_eq (i j₁ j₂ : Bool) (t : Set YState)
    (h : ∀ y : YState, (yReadout y = (j₁, j₂) ∧ yUpdate i y = y) ↔ y ∈ t) :
    (sysY.steadyStateSet (singleBoolVal i) (pairBoolVal j₁ j₂) : Set YState) = t := by
  ext y; exact (mem_steadyStateSet_sysY i j₁ j₂ y).trans (h y)

/-- Exact steady-state matrix `StstS(y)` (`DS--Invariant.tex:2677-2684`). -/
theorem steadyStateSet_sysY :
    (sysY.steadyStateSet (singleBoolVal true) (pairBoolVal true true) : Set YState) = {.p} ∧
    (sysY.steadyStateSet (singleBoolVal true) (pairBoolVal true false) : Set YState) = {.q} ∧
    (sysY.steadyStateSet (singleBoolVal true) (pairBoolVal false true) : Set YState) = ∅ ∧
    (sysY.steadyStateSet (singleBoolVal true) (pairBoolVal false false) : Set YState) = ∅ ∧
    (sysY.steadyStateSet (singleBoolVal false) (pairBoolVal true true) : Set YState) = {.p} ∧
    (sysY.steadyStateSet (singleBoolVal false) (pairBoolVal true false) : Set YState) = ∅ ∧
    (sysY.steadyStateSet (singleBoolVal false) (pairBoolVal false true) : Set YState) = {.r} ∧
    (sysY.steadyStateSet (singleBoolVal false) (pairBoolVal false false) : Set YState) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine steadyStateSet_sysY_eq _ _ _ _ fun y ↦ ?_
    cases y <;>
      (repeat erw [Set.mem_singleton_iff]
       repeat erw [Set.mem_empty_iff_false]
       simp [yReadout, yUpdate])

/-! ### 3. Eight-Box Wiring Diagram `extendedWD` and Factorization (Eq. (30)) -/

/-- Six parallel copies of `boxX`, right-associated as `X ⊞ (X ⊞ (X ⊞ (X ⊞ (X ⊞ X))))`. -/
abbrev boxX6Par : Box Type := boxX.par (boxX.par (boxX.par (boxX.par (boxX.par boxX))))

/-- All eight inner boxes in parallel: `W ⊞ (X^6 ⊞ Y)`. -/
abbrev boxAll : Box Type := boxW.par (boxX6Par.par boxY)

/-- Serial wiring diagram for 2 copies of `boxX`. -/
def serialX2WD : boxX.par boxX ⟶ boxX := serialBoxWD oneBool oneBool oneBool

/-- Serial wiring diagram for 3 copies of `boxX`. -/
def serialX3WD : boxX.par (boxX.par boxX) ⟶ boxX :=
  WiringDiagram.par (𝟙 boxX) serialX2WD ≫ serialX2WD

/-- Serial wiring diagram for 4 copies of `boxX`. -/
def serialX4WD : boxX.par (boxX.par (boxX.par boxX)) ⟶ boxX :=
  WiringDiagram.par (𝟙 boxX) serialX3WD ≫ serialX2WD

/-- Serial wiring diagram for 5 copies of `boxX`. -/
def serialX5WD : boxX.par (boxX.par (boxX.par (boxX.par boxX))) ⟶ boxX :=
  WiringDiagram.par (𝟙 boxX) serialX4WD ≫ serialX2WD

/-- Serial wiring diagram for 6 copies of `boxX`. -/
def serialX6WD : boxX6Par ⟶ boxX :=
  WiringDiagram.par (𝟙 boxX) serialX5WD ≫ serialX2WD

/-- Serial composition wiring diagram `W ⊞ (X ⊞ Y) ⟶ W X^6 Y`. -/
def serialWXYWD : boxW.par (boxX.par boxY) ⟶ boxWXY :=
  WiringDiagram.par (𝟙 boxW) (serialBoxWD oneBool oneBool twoBool) ≫
    serialBoxWD twoBool oneBool twoBool

/-- Serial composition wiring diagram `W ⊞ (X^6 ⊞ Y) ⟶ W X^6 Y` chaining all eight boxes in
series without feedback. -/
def serialWD : boxAll ⟶ boxWXY :=
  WiringDiagram.par (𝟙 boxW) (WiringDiagram.par serialX6WD (𝟙 boxY)) ≫ serialWXYWD

section ExtendedWDDef
open TypedFinSet (inlPort inrPort sumMatch sumCases)

/-- Direct wiring diagram `φ : W ⊞ (X^6 ⊞ Y) ⟶ Z` (Eq. (30)), explicitly encoding every wire
from `Z_in1'` through `W, X_1, ..., X_6, Y` to `Z_out1'` and the feedback wire from `Y_out2` to
`W_in2`. -/
def extendedWD : boxAll ⟶ boxZ :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (sumMatch
        (sumMatch (fun p ↦ inlPort p)
          (fun p ↦ inrPort (inrPort (inrPort (inrPort p)))))
        (sumMatch
          (sumMatch (fun p ↦ inrPort (inlPort p))
            (sumMatch (fun p ↦ inrPort (inrPort (inlPort (inlPort p))))
              (sumMatch (fun p ↦ inrPort (inrPort (inlPort (inrPort (inlPort p)))))
                (sumMatch (fun p ↦ inrPort (inrPort (inlPort (inrPort (inrPort (inlPort p))))))
                  (sumMatch
                    (fun p ↦ inrPort (inrPort (inlPort (inrPort (inrPort (inrPort (inlPort p)))))))
                    (fun p ↦ inrPort (inrPort (inlPort (inrPort (inrPort (inrPort
                      (inrPort (inlPort p)))))))))))))
          (fun p ↦ inrPort (inrPort (inlPort (inrPort (inrPort (inrPort
            (inrPort (inrPort p))))))))))
      (sumCases (sumCases (fun _ ↦ rfl) (fun _ ↦ rfl))
        (sumCases (sumCases (fun _ ↦ rfl) (sumCases (fun _ ↦ rfl) (sumCases (fun _ ↦ rfl)
          (sumCases (fun _ ↦ rfl) (sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))))) (fun _ ↦ rfl))))
    (TypedFinSetHom.of (fun p ↦ inrPort (inrPort (inlPort p))) (fun _ ↦ rfl))

/-- Exact factorization of the eight-box wiring diagram `φ` into serial composition followed by
feedback trace: `extendedWD = serialWD ≫ feedbackWD`. -/
theorem extendedWD_eq_serialWD_comp_feedbackWD : extendedWD = serialWD ≫ feedbackWD := by
  apply WiringDiagram.hom_ext
  · ext p
    cases p using TypedFinSet.sumCases
    iterate 7 (all_goals try (rename_i q; cases q using TypedFinSet.sumCases))
    all_goals
      simp only [extendedWD, serialWD, serialWXYWD, serialX6WD, serialX5WD, serialX4WD,
        serialX3WD, serialX2WD, serialBoxWD, feedbackWD, WiringDiagram.inHom_comp,
        WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_par_inrPort, WiringDiagram.inHom_id,
        WiringDiagram.inHom_mkHom, WiringDiagram.outHom_comp, WiringDiagram.outHom_par,
        WiringDiagram.outHom_id, WiringDiagram.outHom_mkHom, TypedFinSetHom.comp_apply,
        TypedFinSetHom.inl_apply, TypedFinSetHom.inr_apply,
        TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.sumMap_inlPort]
      repeat
        (first
          | erw [TypedFinSetHom.of_apply]
          | simp only [TypedFinSet.sumMatch_inlPort, TypedFinSet.sumMatch_inrPort,
              WiringDiagram.inHom_mkHom, WiringDiagram.inHom_par_inrPort,
              TypedFinSetHom.comp_apply, TypedFinSetHom.sumElim_inlPort,
              TypedFinSetHom.sumElim_inrPort, TypedFinSetHom.sumMap_inlPort,
              TypedFinSetHom.sumMap_inrPort, TypedFinSetHom.inl_apply,
              TypedFinSetHom.inr_apply, TypedFinSetHom.id_apply])
  · ext p
    simp only [extendedWD, serialWD, serialWXYWD, serialX6WD, serialX5WD, serialX4WD,
      serialX3WD, serialX2WD, serialBoxWD, feedbackWD, WiringDiagram.outHom_comp,
      WiringDiagram.outHom_par, WiringDiagram.outHom_id, WiringDiagram.outHom_mkHom,
      TypedFinSetHom.comp_apply]
    erw [TypedFinSetHom.of_apply, TypedFinSetHom.of_apply, TypedFinSetHom.of_apply]
    simp only [TypedFinSetHom.sumMap_inrPort]
    erw [TypedFinSetHom.of_apply]
    simp only [TypedFinSetHom.sumMap_inrPort, TypedFinSetHom.id_apply]

end ExtendedWDDef

/-- Six parallel copies of `sysX`. -/
@[expose] def sysX6Par : DiscreteSystem boxX6Par :=
  sysX.par (sysX.par (sysX.par (sysX.par (sysX.par sysX))))

/-- Serial composition `x^6` of six copies of `sysX`. -/
@[expose] def sysX6 : DiscreteSystem boxX := sysX6Par.wire serialX6WD

/-- All eight component systems placed in parallel: `w ⊠ (x^6 ⊠ y)`. -/
@[expose] def sysAll : DiscreteSystem boxAll := sysW.par (sysX6Par.par sysY)

/-- Serial composition `w x^6 y` of all eight systems before feedback. -/
@[expose] def sysWX6Y : DiscreteSystem boxWXY := sysAll.wire serialWD

/-- The composite discrete dynamical system `z := DS(φ)(w, x, x, x, x, x, x, y)`. -/
@[expose] def sysZ : DiscreteSystem boxZ := sysAll.wire extendedWD

/-- State type `XState^6` of `sysX6`. -/
abbrev X6State : Type := XState × (XState × (XState × (XState × (XState × XState))))

/-- State type `WState × (XState^6 × YState)` of `sysWX6Y` and `sysZ`. -/
abbrev ZState : Type := WState × (X6State × YState)

/-- `Fintype` instance on `sysZ.State`. -/
instance instFintypeSysZState : Fintype sysZ.State := inferInstanceAs (Fintype ZState)

/-- `sysZ` equals the feedback trace of the serial composite `sysWX6Y`. -/
theorem sysZ_eq_wire_feedbackWD : sysZ = sysWX6Y.wire feedbackWD := by
  change sysAll.wire extendedWD = (sysAll.wire serialWD).wire feedbackWD
  rw [extendedWD_eq_serialWD_comp_feedbackWD, DiscreteSystem.wire_comp]

/-- `sysWX6Y` equals the serial composition of `sysW`, `sysX6`, and `sysY`. -/
theorem sysWX6Y_eq_serial_sysX6 :
    sysWX6Y = (sysW.par (sysX6.par sysY)).wire serialWXYWD := by
  change sysAll.wire (WiringDiagram.par (𝟙 boxW) (WiringDiagram.par serialX6WD (𝟙 boxY)) ≫
    serialWXYWD) = _
  rw [← DiscreteSystem.wire_comp]
  congr 1
  simp [sysAll, sysX6, DiscreteSystem.wire_par]

/-- The composite dynamical system `z` has `2 · 3^6 · 4 = 5832` states
(`DS--Invariant.tex:2653`). -/
theorem card_sysZ_state : Fintype.card sysZ.State = 5832 := by
  change Fintype.card ZState = 5832
  simp only [ZState, X6State, Fintype.card_prod, card_WState, card_XState, card_YState]

/-- Functorial factorization of `StstS(z)` in `MatSQuot boxZ` using the monoidal natural
transformation `ststSetDS` (`DS--Invariant.tex:2688-2690`). -/
theorem ststSetDS_sysZ_eq_wire_feedback :
    ststSetDSMap (DSQuot.mk sysZ) =
      MatSQuot.wire feedbackWD
        (MatSQuot.wire serialWXYWD
          (MatSQuot.par (ststSetDSMap (DSQuot.mk sysW))
            (MatSQuot.par (ststSetDSMap (DSQuot.mk sysX6))
              (ststSetDSMap (DSQuot.mk sysY))))) := by
  have hnat : ∀ {X Y : Box Type} (φ : X ⟶ Y) (F : DiscreteSystem X),
      ststSetDSMap (DSQuot.mk (F.wire φ)) = MatSQuot.wire φ (ststSetDSMap (DSQuot.mk F)) := by
    intro X Y φ F
    rw [ststSetDSMap_mk, ststSetDSMap_mk, MatSQuot.wire_mk]
    exact (MatSQuot.sound (DiscreteSystem.steadyStateMatrixWireIso φ F)).symm
  have hpar : ∀ {X₁ X₂ : Box Type} (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂),
      ststSetDSMap (DSQuot.mk (F₁.par F₂)) =
        MatSQuot.par (ststSetDSMap (DSQuot.mk F₁)) (ststSetDSMap (DSQuot.mk F₂)) := by
    intro X₁ X₂ F₁ F₂
    rw [ststSetDSMap_mk, ststSetDSMap_mk, ststSetDSMap_mk, MatSQuot.par_mk]
    exact (MatSQuot.sound (DiscreteSystem.steadyStateMatrixParIso F₁ F₂)).symm
  rw [sysZ_eq_wire_feedbackWD, hnat, sysWX6Y_eq_serial_sysX6, hnat, hpar, hpar]

/-! ### 4. Steady-State Matrix Calculations for `x^6` and `w x^6 y` -/

/-- Tuple constructor for a composite state of `sysX6`. -/
abbrev mkX6 (x₁ x₂ x₃ x₄ x₅ x₆ : XState) : X6State := (x₁, (x₂, (x₃, (x₄, (x₅, x₆)))))

/-- Tuple constructor for a composite state of `sysZ` (and `sysWX6Y`). -/
abbrev mkZ (w : WState) (x₁ x₂ x₃ x₄ x₅ x₆ : XState) (y : YState) : ZState :=
  (w, (mkX6 x₁ x₂ x₃ x₄ x₅ x₆, y))


private lemma encard_insert_foldr {α : Type*} :
    ∀ (l : List α) (b : α), (l ++ [b]).Nodup →
      (l.foldr insert {b} : Set α).encard = ((l.length + 1 : ℕ) : ℕ∞)
  | [], _, _ => by simp
  | a :: l, b, h => by
    have hnd : (l ++ [b]).Nodup := (List.nodup_cons.mp h).2
    have ha : a ∉ (l.foldr insert {b} : Set α) := by
      have ha' := (List.nodup_cons.mp h).1
      clear h
      revert hnd ha'
      induction l with
      | nil => intro _ ha'; simpa using ha'
      | cons c l ih =>
        intro hnd ha'
        simp only [List.foldr_cons, Set.mem_insert_iff, not_or]
        erw [List.mem_cons, not_or] at ha'
        exact ⟨ha'.1, ih (List.nodup_cons.mp hnd).2 ha'.2⟩
    rw [List.foldr_cons, Set.encard_insert_of_notMem ha, encard_insert_foldr l b hnd,
      List.length_cons]
    norm_cast

private lemma encard_six {α : Type*} {a₁ a₂ a₃ a₄ a₅ a₆ : α}
    (h : [a₁, a₂, a₃, a₄, a₅, a₆].Nodup) :
    ({a₁, a₂, a₃, a₄, a₅, a₆} : Set α).encard = 6 :=
  encard_insert_foldr [a₁, a₂, a₃, a₄, a₅] a₆ h

private lemma encard_seven {α : Type*} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α}
    (h : [a₁, a₂, a₃, a₄, a₅, a₆, a₇].Nodup) :
    ({a₁, a₂, a₃, a₄, a₅, a₆, a₇} : Set α).encard = 7 :=
  encard_insert_foldr [a₁, a₂, a₃, a₄, a₅, a₆] a₇ h

private lemma encard_eight {α : Type*} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : α}
    (h : [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈].Nodup) :
    ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈} : Set α).encard = 8 :=
  encard_insert_foldr [a₁, a₂, a₃, a₄, a₅, a₆, a₇] a₈ h

private lemma encard_nine {α : Type*} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : α}
    (h : [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉].Nodup) :
    ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉} : Set α).encard = 9 :=
  encard_insert_foldr [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] a₉ h

private def sysX2 : DiscreteSystem boxX := (sysX.par sysX).wire serialX2WD
private def sysX3 : DiscreteSystem boxX := (sysX.par (sysX.par sysX)).wire serialX3WD
private def sysX4 : DiscreteSystem boxX := (sysX.par (sysX.par (sysX.par sysX))).wire serialX4WD
private def sysX5 : DiscreteSystem boxX :=
  (sysX.par (sysX.par (sysX.par (sysX.par sysX)))).wire serialX5WD

private lemma sysX3_eq : sysX3 = (sysX.par sysX2).wire serialX2WD := by
  simp [sysX3, sysX2, serialX3WD, ← DiscreteSystem.wire_comp, DiscreteSystem.wire_par]
private lemma sysX4_eq : sysX4 = (sysX.par sysX3).wire serialX2WD := by
  simp [sysX4, sysX3, serialX4WD, ← DiscreteSystem.wire_comp, DiscreteSystem.wire_par]
private lemma sysX5_eq : sysX5 = (sysX.par sysX4).wire serialX2WD := by
  simp [sysX5, sysX4, serialX5WD, ← DiscreteSystem.wire_comp, DiscreteSystem.wire_par]
private lemma sysX6_eq : sysX6 = (sysX.par sysX5).wire serialX2WD := by
  simp [sysX6, sysX6Par, sysX5, serialX6WD, ← DiscreteSystem.wire_comp, DiscreteSystem.wire_par]

private abbrev X2State := XState × XState
private abbrev X3State := XState × X2State
private abbrev X4State := XState × X3State
private abbrev X5State := XState × X4State

private lemma mem_sysX_serial_iff (G : DiscreteSystem boxX)
    (i j : Bool) (x₁ : XState) (xs : G.State) :
    (x₁, xs) ∈ (((sysX.par G).wire serialX2WD).steadyStateSet (singleBoolVal i)
        (singleBoolVal j) : Set (sysX.State × G.State)) ↔
      ∃ b : Bool,
        x₁ ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal b) : Set XState) ∧
          xs ∈ G.steadyStateSet (singleBoolVal b) (singleBoolVal j) :=
  mem_steadyStateSet_wire_serialBoxWD_bool sysX G (singleBoolVal i) (singleBoolVal j) x₁ xs

private lemma steadyStateSet_sysX2_eq (i j : Bool) (t : Set X2State)
    (h : ∀ x₁ x₂ : XState,
      (∃ b : Bool,
        x₁ ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal b) : Set XState) ∧
        x₂ ∈ (sysX.steadyStateSet (singleBoolVal b) (singleBoolVal j) : Set XState)) ↔
        (x₁, x₂) ∈ t) :
    (sysX2.steadyStateSet (singleBoolVal i) (singleBoolVal j) : Set X2State) = t := by
  ext ⟨x₁, x₂⟩
  exact (mem_sysX_serial_iff sysX i j x₁ x₂).trans (h x₁ x₂)

private lemma steadyStateSet_sysX3_eq (i j : Bool) (t : Set X3State)
    (h : ∀ (x₁ : XState) (xs : X2State),
      (∃ b : Bool,
        x₁ ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal b) : Set XState) ∧
        xs ∈ (sysX2.steadyStateSet (singleBoolVal b) (singleBoolVal j) : Set X2State)) ↔
        (x₁, xs) ∈ t) :
    (sysX3.steadyStateSet (singleBoolVal i) (singleBoolVal j) : Set X3State) = t :=
  Set.ext fun ⟨x₁, xs⟩ ↦
    ((mem_steadyStateSet_of_eq sysX3_eq _ _ (x₁, xs) (x₁, xs) HEq.rfl).trans
      (mem_sysX_serial_iff sysX2 i j x₁ xs)).trans (h x₁ xs)

private lemma steadyStateSet_sysX4_eq (i j : Bool) (t : Set X4State)
    (h : ∀ (x₁ : XState) (xs : X3State),
      (∃ b : Bool,
        x₁ ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal b) : Set XState) ∧
        xs ∈ (sysX3.steadyStateSet (singleBoolVal b) (singleBoolVal j) : Set X3State)) ↔
        (x₁, xs) ∈ t) :
    (sysX4.steadyStateSet (singleBoolVal i) (singleBoolVal j) : Set X4State) = t :=
  Set.ext fun ⟨x₁, xs⟩ ↦
    ((mem_steadyStateSet_of_eq sysX4_eq _ _ (x₁, xs) (x₁, xs) HEq.rfl).trans
      (mem_sysX_serial_iff sysX3 i j x₁ xs)).trans (h x₁ xs)

private lemma steadyStateSet_sysX5_eq (i j : Bool) (t : Set X5State)
    (h : ∀ (x₁ : XState) (xs : X4State),
      (∃ b : Bool,
        x₁ ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal b) : Set XState) ∧
        xs ∈ (sysX4.steadyStateSet (singleBoolVal b) (singleBoolVal j) : Set X4State)) ↔
        (x₁, xs) ∈ t) :
    (sysX5.steadyStateSet (singleBoolVal i) (singleBoolVal j) : Set X5State) = t :=
  Set.ext fun ⟨x₁, xs⟩ ↦
    ((mem_steadyStateSet_of_eq sysX5_eq _ _ (x₁, xs) (x₁, xs) HEq.rfl).trans
      (mem_sysX_serial_iff sysX4 i j x₁ xs)).trans (h x₁ xs)

private lemma steadyStateSet_sysX6_eq (i j : Bool) (t : Set X6State)
    (h : ∀ (x₁ : XState) (xs : X5State),
      (∃ b : Bool,
        x₁ ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal b) : Set XState) ∧
        xs ∈ (sysX5.steadyStateSet (singleBoolVal b) (singleBoolVal j) : Set X5State)) ↔
        (x₁, xs) ∈ t) :
    (sysX6.steadyStateSet (singleBoolVal i) (singleBoolVal j) : Set X6State) = t :=
  Set.ext fun ⟨x₁, xs⟩ ↦
    ((mem_steadyStateSet_of_eq sysX6_eq _ _ (x₁, xs) (x₁, xs) HEq.rfl).trans
      (mem_sysX_serial_iff sysX5 i j x₁ xs)).trans (h x₁ xs)

private lemma steadyStateSet_sysX2 :
    (sysX2.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set X2State) =
      {(.s1, .s1)} ∧
    (sysX2.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set X2State) =
      {(.s1, .s2), (.s2, .s3)} ∧
    (sysX2.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set X2State) = ∅ ∧
    (sysX2.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set X2State) =
      {(.s3, .s3)} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine steadyStateSet_sysX2_eq _ _ _ fun x₁ x₂ ↦ ?_
    repeat (first | erw [Set.mem_insert_iff] | erw [Set.mem_singleton_iff] |
      erw [Set.mem_empty_iff_false] | erw [Prod.mk.injEq])
    cases x₁ <;> cases x₂ <;> simp [mem_steadyStateSet_sysX, xReadout, xUpdate]

private lemma mem_sysX_serial_cases {G : DiscreteSystem boxX}
    {sTT sTF sFT sFF : Set G.State}
    (hTT : (G.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set G.State) = sTT)
    (hTF : (G.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set G.State) = sTF)
    (hFT : (G.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set G.State) = sFT)
    (hFF : (G.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set G.State) = sFF)
    (x₁ : XState) (xs : G.State) :
    ((∃ b : Bool, x₁ ∈ (sysX.steadyStateSet (singleBoolVal true) (singleBoolVal b) : Set XState) ∧
        xs ∈ G.steadyStateSet (singleBoolVal b) (singleBoolVal true)) ↔
      (x₁ = .s1 ∧ xs ∈ sTT) ∨ (x₁ = .s2 ∧ xs ∈ sFT)) ∧
    ((∃ b : Bool, x₁ ∈ (sysX.steadyStateSet (singleBoolVal true) (singleBoolVal b) : Set XState) ∧
        xs ∈ G.steadyStateSet (singleBoolVal b) (singleBoolVal false)) ↔
      (x₁ = .s1 ∧ xs ∈ sTF) ∨ (x₁ = .s2 ∧ xs ∈ sFF)) ∧
    ((∃ b : Bool, x₁ ∈ (sysX.steadyStateSet (singleBoolVal false) (singleBoolVal b) : Set XState) ∧
        xs ∈ G.steadyStateSet (singleBoolVal b) (singleBoolVal true)) ↔
      x₁ = .s3 ∧ xs ∈ sFT) ∧
    ((∃ b : Bool, x₁ ∈ (sysX.steadyStateSet (singleBoolVal false) (singleBoolVal b) : Set XState) ∧
        xs ∈ G.steadyStateSet (singleBoolVal b) (singleBoolVal false)) ↔
      x₁ = .s3 ∧ xs ∈ sFF) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Bool.exists_bool, mem_steadyStateSet_sysX, xReadout, xUpdate, hTT, hTF, hFT, hFF]
    cases x₁ <;> simp

private lemma steadyStateSet_sysX_serial {G : DiscreteSystem boxX}
    (stst : Bool → Bool → Set (XState × G.State))
    (eqFn : ∀ i j (t : Set (XState × G.State)),
      (∀ (x₁ : XState) (xs : G.State), (∃ b : Bool,
        x₁ ∈ (sysX.steadyStateSet (singleBoolVal i) (singleBoolVal b) : Set XState) ∧
        xs ∈ (G.steadyStateSet (singleBoolVal b) (singleBoolVal j) : Set G.State)) ↔
        (x₁, xs) ∈ t) →
      stst i j = t)
    {sTT sTF sFT sFF : Set G.State}
    (hTT : (G.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set G.State) = sTT)
    (hTF : (G.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set G.State) = sTF)
    (hFT : (G.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set G.State) = sFT)
    (hFF : (G.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set G.State) = sFF) :
    stst true true = (Prod.mk XState.s1 '' sTT) ∪ (Prod.mk XState.s2 '' sFT) ∧
    stst true false = (Prod.mk XState.s1 '' sTF) ∪ (Prod.mk XState.s2 '' sFF) ∧
    stst false true = Prod.mk XState.s3 '' sFT ∧
    stst false false = Prod.mk XState.s3 '' sFF := by
  have h := fun x₁ xs ↦ mem_sysX_serial_cases hTT hTF hFT hFF x₁ xs
  refine ⟨eqFn _ _ _ fun x₁ xs ↦ (h x₁ xs).1.trans ?_,
    eqFn _ _ _ fun x₁ xs ↦ (h x₁ xs).2.1.trans ?_,
    eqFn _ _ _ fun x₁ xs ↦ (h x₁ xs).2.2.1.trans ?_,
    eqFn _ _ _ fun x₁ xs ↦ (h x₁ xs).2.2.2.trans ?_⟩ <;>
  · simp [Set.mem_union, Set.mem_image, Prod.mk.injEq, eq_comm, and_comm]

private lemma steadyStateSet_sysX3 :
    (sysX3.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set X3State) =
      {(.s1, .s1, .s1)} ∧
    (sysX3.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set X3State) =
      {(.s1, .s1, .s2), (.s1, .s2, .s3), (.s2, .s3, .s3)} ∧
    (sysX3.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set X3State) = ∅ ∧
    (sysX3.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set X3State) =
      {(.s3, .s3, .s3)} := by
  obtain ⟨gTT, gTF, gFT, gFF⟩ := steadyStateSet_sysX2
  have h := steadyStateSet_sysX_serial _ steadyStateSet_sysX3_eq gTT gTF gFT gFF
  repeat (first | erw [Set.image_insert_eq] at h | erw [Set.image_singleton] at h |
    erw [Set.image_empty] at h | erw [Set.union_empty] at h | erw [Set.insert_union] at h |
    erw [Set.singleton_union] at h)
  exact h

private lemma steadyStateSet_sysX4 :
    (sysX4.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set X4State) =
      {(.s1, .s1, .s1, .s1)} ∧
    (sysX4.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set X4State) =
      {(.s1, .s1, .s1, .s2), (.s1, .s1, .s2, .s3), (.s1, .s2, .s3, .s3),
       (.s2, .s3, .s3, .s3)} ∧
    (sysX4.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set X4State) = ∅ ∧
    (sysX4.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set X4State) =
      {(.s3, .s3, .s3, .s3)} := by
  obtain ⟨gTT, gTF, gFT, gFF⟩ := steadyStateSet_sysX3
  have h := steadyStateSet_sysX_serial _ steadyStateSet_sysX4_eq gTT gTF gFT gFF
  repeat (first | erw [Set.image_insert_eq] at h | erw [Set.image_singleton] at h |
    erw [Set.image_empty] at h | erw [Set.union_empty] at h | erw [Set.insert_union] at h |
    erw [Set.singleton_union] at h)
  exact h

private lemma steadyStateSet_sysX5 :
    (sysX5.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set X5State) =
      {(.s1, .s1, .s1, .s1, .s1)} ∧
    (sysX5.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set X5State) =
      {(.s1, .s1, .s1, .s1, .s2), (.s1, .s1, .s1, .s2, .s3), (.s1, .s1, .s2, .s3, .s3),
       (.s1, .s2, .s3, .s3, .s3), (.s2, .s3, .s3, .s3, .s3)} ∧
    (sysX5.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set X5State) = ∅ ∧
    (sysX5.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set X5State) =
      {(.s3, .s3, .s3, .s3, .s3)} := by
  obtain ⟨gTT, gTF, gFT, gFF⟩ := steadyStateSet_sysX4
  have h := steadyStateSet_sysX_serial _ steadyStateSet_sysX5_eq gTT gTF gFT gFF
  repeat (first | erw [Set.image_insert_eq] at h | erw [Set.image_singleton] at h |
    erw [Set.image_empty] at h | erw [Set.union_empty] at h | erw [Set.insert_union] at h |
    erw [Set.singleton_union] at h)
  exact h

/-- `(T, T)` entry of `StstS(x)^6`: `{111111}` (`DS--Invariant.tex:2697`). -/
theorem steadyStateSet_sysX6_TT :
    (sysX6.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set X6State) =
      {mkX6 .s1 .s1 .s1 .s1 .s1 .s1} := by
  obtain ⟨gTT, _, gFT, _⟩ := steadyStateSet_sysX5
  refine steadyStateSet_sysX6_eq _ _ _ fun x₁ ⟨x₂, x₃, x₄, x₅, x₆⟩ ↦ ?_
  simp only [Bool.exists_bool, mem_steadyStateSet_sysX, xReadout, xUpdate]
  erw [gTT, gFT]
  repeat (first | erw [Set.mem_singleton_iff] | erw [Set.mem_empty_iff_false] | erw [Prod.mk.injEq])
  cases x₁ <;> simp

/-- `(T, F)` entry of `StstS(x)^6`: six states (`DS--Invariant.tex:2697`). -/
theorem steadyStateSet_sysX6_TF :
    (sysX6.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set X6State) =
      {mkX6 .s1 .s1 .s1 .s1 .s1 .s2, mkX6 .s1 .s1 .s1 .s1 .s2 .s3,
       mkX6 .s1 .s1 .s1 .s2 .s3 .s3, mkX6 .s1 .s1 .s2 .s3 .s3 .s3,
       mkX6 .s1 .s2 .s3 .s3 .s3 .s3, mkX6 .s2 .s3 .s3 .s3 .s3 .s3} := by
  obtain ⟨_, gTF, _, gFF⟩ := steadyStateSet_sysX5
  refine steadyStateSet_sysX6_eq _ _ _ fun x₁ ⟨x₂, x₃, x₄, x₅, x₆⟩ ↦ ?_
  simp only [Bool.exists_bool, mem_steadyStateSet_sysX, xReadout, xUpdate]
  erw [gTF, gFF]
  repeat (first | erw [Set.mem_insert_iff] | erw [Set.mem_singleton_iff] | erw [Prod.mk.injEq])
  cases x₁ <;> simp

/-- `(F, T)` entry of `StstS(x)^6`: `∅` (`DS--Invariant.tex:2698`). -/
theorem steadyStateSet_sysX6_FT :
    (sysX6.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set X6State) = ∅ := by
  obtain ⟨gTT, _, gFT, _⟩ := steadyStateSet_sysX5
  refine steadyStateSet_sysX6_eq _ _ _ fun x₁ ⟨x₂, x₃, x₄, x₅, x₆⟩ ↦ ?_
  simp only [Bool.exists_bool, mem_steadyStateSet_sysX, xReadout, xUpdate]
  erw [gTT, gFT]
  repeat (first | erw [Set.mem_singleton_iff] | erw [Set.mem_empty_iff_false])
  cases x₁ <;> simp

/-- `(F, F)` entry of `StstS(x)^6`: the six-digit state `{333333}` (correcting the seven-digit
printout `{3333333}` in `DS--Invariant.tex:2698`). -/
theorem steadyStateSet_sysX6_FF :
    (sysX6.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set X6State) =
      {mkX6 .s3 .s3 .s3 .s3 .s3 .s3} := by
  obtain ⟨_, gTF, _, gFF⟩ := steadyStateSet_sysX5
  refine steadyStateSet_sysX6_eq _ _ _ fun x₁ ⟨x₂, x₃, x₄, x₅, x₆⟩ ↦ ?_
  simp only [Bool.exists_bool, mem_steadyStateSet_sysX, xReadout, xUpdate]
  erw [gTF, gFF]
  repeat (first | erw [Set.mem_insert_iff] | erw [Set.mem_singleton_iff] | erw [Prod.mk.injEq])
  cases x₁ <;> simp

/-- Exact steady-state counts of `sysX6`: `(1, 6, 0, 1)`. -/
theorem steadyStateCount_sysX6 :
    sysX6.steadyStateCount (singleBoolVal true) (singleBoolVal true) = 1 ∧
    sysX6.steadyStateCount (singleBoolVal true) (singleBoolVal false) = 6 ∧
    sysX6.steadyStateCount (singleBoolVal false) (singleBoolVal true) = 0 ∧
    sysX6.steadyStateCount (singleBoolVal false) (singleBoolVal false) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [DiscreteSystem.steadyStateCount_eq_encard, steadyStateSet_sysX6_TT]
    exact Set.encard_singleton _
  · exact (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard steadyStateSet_sysX6_TF).trans (encard_six (α := X6State) (by decide)))
  · rw [DiscreteSystem.steadyStateCount_eq_encard, steadyStateSet_sysX6_FT]
    exact Set.encard_empty
  · rw [DiscreteSystem.steadyStateCount_eq_encard, steadyStateSet_sysX6_FF]
    exact Set.encard_singleton _

private lemma sysWX6Y_eq_nested :
    sysWX6Y = (sysW.par ((sysX6.par sysY).wire (serialBoxWD oneBool oneBool twoBool))).wire
      (serialBoxWD twoBool oneBool twoBool) := by
  rw [sysWX6Y_eq_serial_sysX6, serialWXYWD, ← DiscreteSystem.wire_comp, DiscreteSystem.wire_par,
    DiscreteSystem.wire_id]

/-- Characterization of `(i, j)`-steady states of `sysWX6Y` via the two intermediate Boolean signals
between `W`, `X^6`, and `Y`. -/
theorem mem_steadyStateSet_sysWX6Y (i₁ i₂ j₁ j₂ : Bool)
    (w : WState) (xs : X6State) (y : YState) :
    (w, (xs, y)) ∈
        (sysWX6Y.steadyStateSet (pairBoolVal i₁ i₂) (pairBoolVal j₁ j₂) : Set ZState) ↔
      ∃ b₁ b₂ : Bool,
        w ∈ (sysW.steadyStateSet (pairBoolVal i₁ i₂) (singleBoolVal b₁) : Set WState) ∧
          xs ∈ (sysX6.steadyStateSet (singleBoolVal b₁) (singleBoolVal b₂) : Set X6State) ∧
            y ∈ (sysY.steadyStateSet (singleBoolVal b₂) (pairBoolVal j₁ j₂) : Set YState) := by
  refine (mem_steadyStateSet_of_eq sysWX6Y_eq_nested _ _ (w, (xs, y)) (w, (xs, y)) HEq.rfl).trans
    ?_
  refine (mem_steadyStateSet_wire_serialBoxWD_bool sysW
    ((sysX6.par sysY).wire (serialBoxWD oneBool oneBool twoBool))
    (pairBoolVal i₁ i₂) (pairBoolVal j₁ j₂) w (xs, y)).trans ?_
  exact ⟨fun ⟨b₁, hw, hxy⟩ ↦
      let ⟨b₂, hx, hy⟩ := (mem_steadyStateSet_wire_serialBoxWD_bool sysX6 sysY _ _ xs y).mp hxy
      ⟨b₁, b₂, hw, hx, hy⟩,
    fun ⟨b₁, b₂, hw, hx, hy⟩ ↦
      ⟨b₁, hw, (mem_steadyStateSet_wire_serialBoxWD_bool sysX6 sysY _ _ xs y).mpr ⟨b₂, hx, hy⟩⟩⟩

private lemma steadyStateSet_sysWX6Y_eq (i₁ i₂ j₁ j₂ : Bool) (t : Set ZState)
    (h : ∀ (w : WState) (xs : X6State) (y : YState),
      (∃ b₁ b₂ : Bool,
        w ∈ (sysW.steadyStateSet (pairBoolVal i₁ i₂) (singleBoolVal b₁) : Set WState) ∧
        xs ∈ (sysX6.steadyStateSet (singleBoolVal b₁) (singleBoolVal b₂) : Set X6State) ∧
        y ∈ (sysY.steadyStateSet (singleBoolVal b₂) (pairBoolVal j₁ j₂) : Set YState)) ↔
        (w, (xs, y)) ∈ t) :
    (sysWX6Y.steadyStateSet (pairBoolVal i₁ i₂) (pairBoolVal j₁ j₂) : Set ZState) = t := by
  refine Set.ext fun s ↦ ?_
  rcases s with ⟨w, xs, y⟩
  exact (mem_steadyStateSet_sysWX6Y i₁ i₂ j₁ j₂ w xs y).trans (h w xs y)

private lemma steadyStateSet_sysWX6Y_entry_eq (i₁ i₂ j₁ j₂ : Bool) (t : Set ZState)
    (h : ∀ (w : WState) (xs : X6State) (y : YState),
      ((wReadout w = true ∧ wUpdate (i₁, i₂) w = w ∧
          ((xs = mkX6 .s1 .s1 .s1 .s1 .s1 .s1 ∧
            yReadout y = (j₁, j₂) ∧ yUpdate true y = y) ∨
           (xs ∈ ({mkX6 .s1 .s1 .s1 .s1 .s1 .s2, mkX6 .s1 .s1 .s1 .s1 .s2 .s3,
             mkX6 .s1 .s1 .s1 .s2 .s3 .s3, mkX6 .s1 .s1 .s2 .s3 .s3 .s3,
             mkX6 .s1 .s2 .s3 .s3 .s3 .s3, mkX6 .s2 .s3 .s3 .s3 .s3 .s3} : Set X6State) ∧
            yReadout y = (j₁, j₂) ∧ yUpdate false y = y))) ∨
       (wReadout w = false ∧ wUpdate (i₁, i₂) w = w ∧
          xs = mkX6 .s3 .s3 .s3 .s3 .s3 .s3 ∧
          yReadout y = (j₁, j₂) ∧ yUpdate false y = y)) ↔
        (w, (xs, y)) ∈ t) :
    (sysWX6Y.steadyStateSet (pairBoolVal i₁ i₂) (pairBoolVal j₁ j₂) : Set ZState) = t := by
  refine steadyStateSet_sysWX6Y_eq i₁ i₂ j₁ j₂ t fun w xs y ↦ ?_
  simp only [Bool.exists_bool, mem_steadyStateSet_sysW, mem_steadyStateSet_sysY]
  erw [steadyStateSet_sysX6_TT, steadyStateSet_sysX6_TF, steadyStateSet_sysX6_FT,
    steadyStateSet_sysX6_FF]
  erw [Set.mem_singleton_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
  exact (by tauto : _ ↔ _).trans (h w xs y)

private lemma steadyStateSet_sysWX6Y_rows :
    ((sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal true true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .p, mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .p,
       mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .p, mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p,
       mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .p, mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .p,
       mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .p, mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .p} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal true false) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .q} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal false true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .r, mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .r,
       mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .r, mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .r,
       mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .r, mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .r,
       mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal false false) : Set ZState) = ∅) ∧
    ((sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal true true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .p, mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .p,
       mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .p, mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p,
       mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .p, mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .p,
       mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .p} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal true false) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .q} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal false true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .r, mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .r,
       mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .r, mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .r,
       mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .r, mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .r} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal false false) : Set ZState) =
      ∅) ∧
    ((sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal true true) : Set ZState) =
      {mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .p} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal true false) : Set ZState) = ∅ ∧
     (sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal false true) : Set ZState) =
      {mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r} ∧
     (sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal false false) : Set ZState) =
      ∅) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  · refine steadyStateSet_sysWX6Y_entry_eq _ _ _ _ _ fun w xs y ↦ ?_
    repeat (first | erw [Set.mem_insert_iff] | erw [Set.mem_singleton_iff] |
      erw [Set.mem_empty_iff_false])
    simp only [wReadout, wUpdate, yReadout, yUpdate, mkZ, mkX6, Prod.mk.injEq]
    cases w <;> cases y <;> simp

/-- Exact steady-state sets of `sysWX6Y` (`DS--Invariant.tex:2704-2730`), row `TT`. -/
theorem steadyStateSet_sysWX6Y_TT :
    (sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal true true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .p, mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .p,
       mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .p, mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p,
       mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .p, mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .p,
       mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .p, mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .p} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal true false) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .q} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal false true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .r, mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .r,
       mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .r, mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .r,
       mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .r, mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .r,
       mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal true true) (pairBoolVal false false) : Set ZState) =
      ∅ :=
  steadyStateSet_sysWX6Y_rows.1

/-- Exact steady-state sets of `sysWX6Y` (`DS--Invariant.tex:2704-2730`), row `TF`. -/
theorem steadyStateSet_sysWX6Y_TF :
    (sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal true true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .p, mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .p,
       mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .p, mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p,
       mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .p, mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .p,
       mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .p} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal true false) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .q} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal false true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .r, mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .r,
       mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .r, mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .r,
       mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .r, mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .r} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal true false) (pairBoolVal false false) : Set ZState) =
      ∅ :=
  steadyStateSet_sysWX6Y_rows.2.1

/-- Exact steady-state sets of `sysWX6Y` (`DS--Invariant.tex:2704-2730`), row `FT`. -/
theorem steadyStateSet_sysWX6Y_FT :
    (sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal true true) : Set ZState) =
      {mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .p} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal true false) : Set ZState) = ∅ ∧
    (sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal false true) : Set ZState) =
      {mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r} ∧
    (sysWX6Y.steadyStateSet (pairBoolVal false true) (pairBoolVal false false) : Set ZState) =
      ∅ :=
  steadyStateSet_sysWX6Y_rows.2.2

/-- Exact steady-state sets of `sysWX6Y` (`DS--Invariant.tex:2704-2730`), row `FF`: all empty. -/
theorem steadyStateSet_sysWX6Y_FF (j₁ j₂ : Bool) :
    (sysWX6Y.steadyStateSet (pairBoolVal false false) (pairBoolVal j₁ j₂) : Set ZState) = ∅ := by
  refine steadyStateSet_sysWX6Y_eq _ _ _ _ _ fun w xs y ↦ ?_
  simp only [Bool.exists_bool, mem_steadyStateSet_sysW, wReadout, wUpdate]
  erw [Set.mem_empty_iff_false]
  cases w <;> simp

/-- Steady-state counts of `sysWX6Y` matching `DS--Invariant.tex:2704-2730`:
`(8, 1, 7, 0)`, `(7, 1, 6, 0)`, `(1, 0, 1, 0)`, `(0, 0, 0, 0)`. -/
theorem steadyStateCount_sysWX6Y :
    (sysWX6Y.steadyStateCount (pairBoolVal true true) (pairBoolVal true true) = 8 ∧
     sysWX6Y.steadyStateCount (pairBoolVal true true) (pairBoolVal true false) = 1 ∧
     sysWX6Y.steadyStateCount (pairBoolVal true true) (pairBoolVal false true) = 7 ∧
     sysWX6Y.steadyStateCount (pairBoolVal true true) (pairBoolVal false false) = 0) ∧
    (sysWX6Y.steadyStateCount (pairBoolVal true false) (pairBoolVal true true) = 7 ∧
     sysWX6Y.steadyStateCount (pairBoolVal true false) (pairBoolVal true false) = 1 ∧
     sysWX6Y.steadyStateCount (pairBoolVal true false) (pairBoolVal false true) = 6 ∧
     sysWX6Y.steadyStateCount (pairBoolVal true false) (pairBoolVal false false) = 0) ∧
    (sysWX6Y.steadyStateCount (pairBoolVal false true) (pairBoolVal true true) = 1 ∧
     sysWX6Y.steadyStateCount (pairBoolVal false true) (pairBoolVal true false) = 0 ∧
     sysWX6Y.steadyStateCount (pairBoolVal false true) (pairBoolVal false true) = 1 ∧
     sysWX6Y.steadyStateCount (pairBoolVal false true) (pairBoolVal false false) = 0) ∧
    (∀ j₁ j₂ : Bool,
     sysWX6Y.steadyStateCount (pairBoolVal false false) (pairBoolVal j₁ j₂) = 0) := by
  obtain ⟨hTT1, hTT2, hTT3, hTT4⟩ := steadyStateSet_sysWX6Y_TT
  obtain ⟨hTF1, hTF2, hTF3, hTF4⟩ := steadyStateSet_sysWX6Y_TF
  obtain ⟨hFT1, hFT2, hFT3, hFT4⟩ := steadyStateSet_sysWX6Y_FT
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hTT1).trans
        (encard_eight (α := ZState) (by simp [List.nodup_cons, mkZ, mkX6])))
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hTT2]; exact Set.encard_singleton _
  · exact (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hTT3).trans
        (encard_seven (α := ZState) (by simp [List.nodup_cons, mkZ, mkX6])))
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hTT4]; exact Set.encard_empty
  · exact (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hTF1).trans
        (encard_seven (α := ZState) (by simp [List.nodup_cons, mkZ, mkX6])))
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hTF2]; exact Set.encard_singleton _
  · exact (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hTF3).trans
        (encard_six (α := ZState) (by simp [List.nodup_cons, mkZ, mkX6])))
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hTF4]; exact Set.encard_empty
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hFT1]; exact Set.encard_singleton _
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hFT2]; exact Set.encard_empty
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hFT3]; exact Set.encard_singleton _
  · rw [DiscreteSystem.steadyStateCount_eq_encard, hFT4]; exact Set.encard_empty
  · intro j₁ j₂
    rw [DiscreteSystem.steadyStateCount_eq_encard,
      steadyStateSet_sysWX6Y_FF]; exact Set.encard_empty

/-! ### 5. Exact Steady-State Matrix of `sysZ` (`DS--Invariant.tex:2732-2746`) -/

private lemma mem_steadyStateSet_sysZ_iff (a b : Bool) (s : ZState) :
    s ∈ (sysZ.steadyStateSet (singleBoolVal a) (singleBoolVal b) : Set ZState) ↔
      ∃ k : Bool,
        s ∈ (sysWX6Y.steadyStateSet (pairBoolVal a k) (pairBoolVal b k) : Set ZState) := by
  refine (mem_steadyStateSet_of_eq sysZ_eq_wire_feedbackWD _ _ s s HEq.rfl).trans ?_
  exact mem_steadyStateSet_wire_feedbackWD sysWX6Y a b s

private lemma steadyStateSet_sysZ_eq (a b : Bool) (t : Set ZState)
    (h : ∀ s : ZState,
      (∃ k : Bool,
        s ∈ (sysWX6Y.steadyStateSet (pairBoolVal a k) (pairBoolVal b k) : Set ZState)) ↔ s ∈ t) :
    (sysZ.steadyStateSet (singleBoolVal a) (singleBoolVal b) : Set ZState) = t := by
  refine Set.ext fun s ↦ ?_
  exact (mem_steadyStateSet_sysZ_iff a b s).trans (h s)

/-- `(T, T)` entry of `StstS(z)`: 9 steady states (`DS--Invariant.tex:2739`). -/
theorem steadyStateSet_sysZ_TT :
    (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .p, mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .p,
       mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .p, mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p,
       mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .p, mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .p,
       mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .p, mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .p,
       mkZ .a .s1 .s1 .s1 .s1 .s1 .s1 .q} := by
  refine steadyStateSet_sysZ_eq true true _ fun s ↦ ?_
  simp only [Bool.exists_bool]
  erw [steadyStateSet_sysWX6Y_TT.1, steadyStateSet_sysWX6Y_TF.2.1]
  repeat erw [Set.mem_insert_iff]
  repeat erw [Set.mem_singleton_iff]
  tauto

/-- `(T, F)` entry of `StstS(z)`: 7 steady states (`DS--Invariant.tex:2740`). -/
theorem steadyStateSet_sysZ_TF :
    (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set ZState) =
      {mkZ .a .s1 .s1 .s1 .s1 .s1 .s2 .r, mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .r,
       mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .r, mkZ .a .s1 .s1 .s2 .s3 .s3 .s3 .r,
       mkZ .a .s1 .s2 .s3 .s3 .s3 .s3 .r, mkZ .a .s2 .s3 .s3 .s3 .s3 .s3 .r,
       mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r} := by
  refine steadyStateSet_sysZ_eq true false _ fun s ↦ ?_
  simp only [Bool.exists_bool]
  erw [steadyStateSet_sysWX6Y_TT.2.2.1, steadyStateSet_sysWX6Y_TF.2.2.2]
  repeat erw [Set.mem_insert_iff]
  repeat erw [Set.mem_singleton_iff]
  repeat erw [Set.mem_empty_iff_false]
  tauto

/-- `(F, T)` entry of `StstS(z)`: 1 steady state `{b333333p}` (`DS--Invariant.tex:2743`). -/
theorem steadyStateSet_sysZ_FT :
    (sysZ.steadyStateSet (singleBoolVal false) (singleBoolVal true) : Set ZState) =
      {mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .p} := by
  refine steadyStateSet_sysZ_eq false true _ fun s ↦ ?_
  simp only [Bool.exists_bool]
  erw [steadyStateSet_sysWX6Y_FT.1, steadyStateSet_sysWX6Y_FF]
  repeat erw [Set.mem_singleton_iff]
  repeat erw [Set.mem_empty_iff_false]
  tauto

/-- `(F, F)` entry of `StstS(z)`: 1 steady state `{b333333r}` (`DS--Invariant.tex:2744`). -/
theorem steadyStateSet_sysZ_FF :
    (sysZ.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set ZState) =
      {mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r} := by
  refine steadyStateSet_sysZ_eq false false _ fun s ↦ ?_
  simp only [Bool.exists_bool]
  erw [steadyStateSet_sysWX6Y_FT.2.2.1, steadyStateSet_sysWX6Y_FF]
  repeat erw [Set.mem_singleton_iff]
  repeat erw [Set.mem_empty_iff_false]
  tauto

/-- Exact steady-state counts of `sysZ`: `9, 7, 1, 1`. -/
theorem steadyStateCount_sysZ_TT :
    sysZ.steadyStateCount (singleBoolVal true) (singleBoolVal true) = 9 :=
  (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
    ((congrArg Set.encard steadyStateSet_sysZ_TT).trans
      (encard_nine (α := ZState) (by simp [List.nodup_cons, mkZ, mkX6])))

theorem steadyStateCount_sysZ_TF :
    sysZ.steadyStateCount (singleBoolVal true) (singleBoolVal false) = 7 :=
  (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
    ((congrArg Set.encard steadyStateSet_sysZ_TF).trans
      (encard_seven (α := ZState) (by simp [List.nodup_cons, mkZ, mkX6])))

theorem steadyStateCount_sysZ_FT :
    sysZ.steadyStateCount (singleBoolVal false) (singleBoolVal true) = 1 := by
  rw [DiscreteSystem.steadyStateCount_eq_encard, steadyStateSet_sysZ_FT]
  exact Set.encard_singleton _

theorem steadyStateCount_sysZ_FF :
    sysZ.steadyStateCount (singleBoolVal false) (singleBoolVal false) = 1 := by
  rw [DiscreteSystem.steadyStateCount_eq_encard, steadyStateSet_sysZ_FF]
  exact Set.encard_singleton _

/-- Agreement of the `MatSQuot` entrywise cardinalities of `ststSetDSMap (DSQuot.mk sysZ)` with
the steady-state counts `9, 7, 1, 1`. -/
theorem encard_ststSetDS_sysZ :
    (ststSetDSMap (DSQuot.mk sysZ)).encard (singleBoolVal true) (singleBoolVal true) = 9 ∧
    (ststSetDSMap (DSQuot.mk sysZ)).encard (singleBoolVal true) (singleBoolVal false) = 7 ∧
    (ststSetDSMap (DSQuot.mk sysZ)).encard (singleBoolVal false) (singleBoolVal true) = 1 ∧
    (ststSetDSMap (DSQuot.mk sysZ)).encard (singleBoolVal false) (singleBoolVal false) = 1 := by
  simp only [MatSQuot.encard_ststSetDS, DSQuot.steadyStateCount_mk,
    steadyStateCount_sysZ_TT, steadyStateCount_sysZ_TF,
    steadyStateCount_sysZ_FT, steadyStateCount_sysZ_FF, and_self]

/-! ### 6. Direct Dynamics, Positive Checks, and Source Note (`DS--Invariant.tex:2749`) -/

private lemma sysX6_readout (x₁ x₂ x₃ x₄ x₅ x₆ : XState) :
    sysX6.readout (mkX6 x₁ x₂ x₃ x₄ x₅ x₆) = singleBoolVal (xReadout x₆) := by
  have h6 := readout_apply_of_eq sysX6_eq (mkX6 x₁ x₂ x₃ x₄ x₅ x₆) (x₁, (x₂, x₃, x₄, x₅, x₆))
    HEq.rfl
  have h5 := readout_apply_of_eq sysX5_eq (x₂, x₃, x₄, x₅, x₆) (x₂, (x₃, x₄, x₅, x₆)) HEq.rfl
  have h4 := readout_apply_of_eq sysX4_eq (x₃, x₄, x₅, x₆) (x₃, (x₄, x₅, x₆)) HEq.rfl
  have h3 := readout_apply_of_eq sysX3_eq (x₄, x₅, x₆) (x₄, (x₅, x₆)) HEq.rfl
  exact h6.trans ((wire_serialBoxWD_readout sysX sysX5 x₁ (x₂, x₃, x₄, x₅, x₆)).trans
    (h5.trans ((wire_serialBoxWD_readout sysX sysX4 x₂ (x₃, x₄, x₅, x₆)).trans
      (h4.trans ((wire_serialBoxWD_readout sysX sysX3 x₃ (x₄, x₅, x₆)).trans
        (h3.trans ((wire_serialBoxWD_readout sysX sysX2 x₄ (x₅, x₆)).trans
          (wire_serialBoxWD_readout sysX sysX x₅ x₆))))))))

private lemma sysX_update_apply (b : Bool) (x : XState) :
    sysX.update (singleBoolVal b, x) = xUpdate b x := by
  change xUpdate (typeProdSingleEquiv Bool (singleBoolVal b)) x = _; simp

private lemma sysX_step_update {G : DiscreteSystem boxX} (b : Bool) (x : XState) (xs : G.State) :
    ((sysX.par G).wire serialX2WD).update (singleBoolVal b, (x, xs)) =
      (xUpdate b x, G.update (singleBoolVal (xReadout x), xs)) := by
  have h := wire_serialBoxWD_update sysX G (singleBoolVal b) x xs
  exact h.trans (Prod.ext (sysX_update_apply b x) rfl)

private lemma sysX6_update (i : Bool) (x₁ x₂ x₃ x₄ x₅ x₆ : XState) :
    sysX6.update (singleBoolVal i, mkX6 x₁ x₂ x₃ x₄ x₅ x₆) =
      mkX6 (xUpdate i x₁) (xUpdate (xReadout x₁) x₂) (xUpdate (xReadout x₂) x₃)
        (xUpdate (xReadout x₃) x₄) (xUpdate (xReadout x₄) x₅) (xUpdate (xReadout x₅) x₆) := by
  have h6 : sysX6.update (singleBoolVal i, mkX6 x₁ x₂ x₃ x₄ x₅ x₆) =
      (xUpdate i x₁, sysX5.update (singleBoolVal (xReadout x₁), (x₂, x₃, x₄, x₅, x₆))) :=
    (eq_of_heq (update_apply_of_eq sysX6_eq _ _ _ HEq.rfl)).trans (sysX_step_update i x₁ _)
  have h5 : sysX5.update (singleBoolVal (xReadout x₁), (x₂, x₃, x₄, x₅, x₆)) =
      (xUpdate (xReadout x₁) x₂,
        sysX4.update (singleBoolVal (xReadout x₂), (x₃, x₄, x₅, x₆))) :=
    (eq_of_heq (update_apply_of_eq sysX5_eq _ _ _ HEq.rfl)).trans (sysX_step_update _ x₂ _)
  have h4 : sysX4.update (singleBoolVal (xReadout x₂), (x₃, x₄, x₅, x₆)) =
      (xUpdate (xReadout x₂) x₃,
        sysX3.update (singleBoolVal (xReadout x₃), (x₄, x₅, x₆))) :=
    (eq_of_heq (update_apply_of_eq sysX4_eq _ _ _ HEq.rfl)).trans (sysX_step_update _ x₃ _)
  have h3 : sysX3.update (singleBoolVal (xReadout x₃), (x₄, x₅, x₆)) =
      (xUpdate (xReadout x₃) x₄, sysX2.update (singleBoolVal (xReadout x₄), (x₅, x₆))) :=
    (eq_of_heq (update_apply_of_eq sysX3_eq _ _ _ HEq.rfl)).trans (sysX_step_update _ x₄ _)
  have h2 : sysX2.update (singleBoolVal (xReadout x₄), (x₅, x₆)) =
      (xUpdate (xReadout x₄) x₅, xUpdate (xReadout x₅) x₆) :=
    (sysX_step_update (G := sysX) (xReadout x₄) x₅ x₆).trans
      (Prod.ext rfl (sysX_update_apply _ x₆))
  exact h6.trans (Prod.ext rfl (h5.trans (Prod.ext rfl (h4.trans (Prod.ext rfl
    (h3.trans (Prod.ext rfl h2)))))))

private lemma sysWX6Y_readout (w : WState) (x₁ x₂ x₃ x₄ x₅ x₆ : XState) (y : YState) :
    sysWX6Y.readout (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) = pairBoolVal (yReadout y).1 (yReadout y).2 := by
  have h := readout_apply_of_eq sysWX6Y_eq_nested
    (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) (w, (mkX6 x₁ x₂ x₃ x₄ x₅ x₆, y)) HEq.rfl
  exact h.trans ((wire_serialBoxWD_readout sysW
    ((sysX6.par sysY).wire (serialBoxWD oneBool oneBool twoBool)) w
    (mkX6 x₁ x₂ x₃ x₄ x₅ x₆, y)).trans
      (wire_serialBoxWD_readout sysX6 sysY (mkX6 x₁ x₂ x₃ x₄ x₅ x₆) y))

/-- Direct readout formula for `sysZ`: the output of `z` is the first output of layer `y`. -/
theorem sysZ_readout_mkZ (w : WState) (x₁ x₂ x₃ x₄ x₅ x₆ : XState) (y : YState) :
    sysZ.readout (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) = singleBoolVal (yReadout y).1 := by
  have h := readout_apply_of_eq sysZ_eq_wire_feedbackWD
    (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) HEq.rfl
  refine h.trans ?_
  change voutp feedbackWD (sysWX6Y.readout (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y)) = _
  rw [sysWX6Y_readout, voutp_feedbackWD]

/-- Direct layer-by-layer update formula for `sysZ`: each layer receives the readout of the
preceding layer, while layer `w` receives `(i, (yReadout y).2)`. -/
theorem sysZ_update_mkZ (i : Bool) (w : WState) (x₁ x₂ x₃ x₄ x₅ x₆ : XState) (y : YState) :
    sysZ.update (singleBoolVal i, mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) =
      mkZ (wUpdate (i, (yReadout y).2) w)
        (xUpdate (wReadout w) x₁)
        (xUpdate (xReadout x₁) x₂)
        (xUpdate (xReadout x₂) x₃)
        (xUpdate (xReadout x₃) x₄)
        (xUpdate (xReadout x₄) x₅)
        (xUpdate (xReadout x₅) x₆)
        (yUpdate (xReadout x₆) y) := by
  have h1 : sysZ.update (singleBoolVal i, mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) =
      (sysWX6Y.wire feedbackWD).update (singleBoolVal i, mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) :=
    eq_of_heq (update_apply_of_eq sysZ_eq_wire_feedbackWD _ _ _ HEq.rfl)
  have h2 : sysWX6Y.update (pairBoolVal i (yReadout y).2, mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) =
      ((sysW.par ((sysX6.par sysY).wire (serialBoxWD oneBool oneBool twoBool))).wire
        (serialBoxWD twoBool oneBool twoBool)).update
          (pairBoolVal i (yReadout y).2, (w, (mkX6 x₁ x₂ x₃ x₄ x₅ x₆, y))) :=
    eq_of_heq (update_apply_of_eq sysWX6Y_eq_nested _ _ _ HEq.rfl)
  have h3 := wire_serialBoxWD_update sysW
    ((sysX6.par sysY).wire (serialBoxWD oneBool oneBool twoBool))
    (pairBoolVal i (yReadout y).2) w (mkX6 x₁ x₂ x₃ x₄ x₅ x₆, y)
  have h4 := wire_serialBoxWD_update sysX6 sysY
    (singleBoolVal (wReadout w)) (mkX6 x₁ x₂ x₃ x₄ x₅ x₆) y
  have hw : sysW.update (pairBoolVal i (yReadout y).2, w) = wUpdate (i, (yReadout y).2) w := by
    change wUpdate (pairBoolEquiv (pairBoolVal i (yReadout y).2)) w = _; simp
  have hy : sysY.update (singleBoolVal (xReadout x₆), y) = yUpdate (xReadout x₆) y := by
    change yUpdate (typeProdSingleEquiv Bool (singleBoolVal (xReadout x₆))) y = _; simp
  refine h1.trans ?_
  change sysWX6Y.update (vinp feedbackWD (singleBoolVal i,
    sysWX6Y.readout (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y)), mkZ w x₁ x₂ x₃ x₄ x₅ x₆ y) = _
  rw [sysWX6Y_readout, vinp_feedbackWD]
  refine h2.trans (h3.trans (Prod.ext hw ?_))
  refine h4.trans (Prod.ext (sysX6_update (wReadout w) x₁ x₂ x₃ x₄ x₅ x₆) ?_)
  rw [sysX6_readout, hy]

/-- When layer `y` is in state `p`, `sysZ` outputs `true` (`DS--Invariant.tex:2751`). -/
theorem sysZ_readout_p (w : WState) (x₁ x₂ x₃ x₄ x₅ x₆ : XState) :
    sysZ.readout (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ .p) = singleBoolVal true := by
  rw [sysZ_readout_mkZ, yReadout]

/-- When layer `y` is in state `r`, `sysZ` outputs `false` (`DS--Invariant.tex:2751`). -/
theorem sysZ_readout_r (w : WState) (x₁ x₂ x₃ x₄ x₅ x₆ : XState) :
    sysZ.readout (mkZ w x₁ x₂ x₃ x₄ x₅ x₆ .r) = singleBoolVal false := by
  rw [sysZ_readout_mkZ, yReadout]

/-- Positive verification: `a111123p` is a `(T, T)`-steady state of `sysZ`. -/
theorem mem_steadyStateSet_sysZ_a111123p :
    mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .p ∈
      (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set ZState) :=
  (DiscreteSystem.mem_steadyStateSet sysZ _ _ _).mpr
    ⟨by rw [sysZ_readout_mkZ]; rfl, by rw [sysZ_update_mkZ]; rfl⟩

/-- Positive verification: `a111233p` is a `(T, T)`-steady state of `sysZ`. -/
theorem mem_steadyStateSet_sysZ_a111233p :
    mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p ∈
      (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set ZState) :=
  (DiscreteSystem.mem_steadyStateSet sysZ _ _ _).mpr
    ⟨by rw [sysZ_readout_mkZ]; rfl, by rw [sysZ_update_mkZ]; rfl⟩

/-- Positive verification: `b333333r` is a `(T, F)`-steady state of `sysZ`
(`DS--Invariant.tex:2749`). -/
theorem mem_steadyStateSet_sysZ_b333333r_TF :
    mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r ∈
      (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal false) : Set ZState) :=
  (DiscreteSystem.mem_steadyStateSet sysZ _ _ _).mpr
    ⟨by rw [sysZ_readout_mkZ]; rfl, by rw [sysZ_update_mkZ]; rfl⟩

/-- Positive verification: `b333333r` is also an `(F, F)`-steady state of `sysZ`. -/
theorem mem_steadyStateSet_sysZ_b333333r_FF :
    mkZ .b .s3 .s3 .s3 .s3 .s3 .s3 .r ∈
      (sysZ.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set ZState) :=
  (DiscreteSystem.mem_steadyStateSet sysZ _ _ _).mpr
    ⟨by rw [sysZ_readout_mkZ]; rfl, by rw [sysZ_update_mkZ]; rfl⟩

/-- One step of `sysZ` on input `T` sends `a111223p` to `a111233p`, because the 4th `x`-layer in
state `2` outputs `F`, driving the 5th `x`-layer from state `2` to state `3`. -/
theorem sysZ_update_a111223p :
    sysZ.update (singleBoolVal true, mkZ .a .s1 .s1 .s1 .s2 .s2 .s3 .p) =
      mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p := by
  rw [sysZ_update_mkZ]; rfl

/-- Source note (`DS--Invariant.tex:2749`): `'a111223p'` is NOT a `(T, T)`-steady state of
`sysZ`. -/
theorem not_mem_steadyStateSet_sysZ_a111223p_TT :
    mkZ .a .s1 .s1 .s1 .s2 .s2 .s3 .p ∉
      (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set ZState) := by
  intro h
  have hupd := ((DiscreteSystem.mem_steadyStateSet sysZ _ _ _).mp h).2
  rw [sysZ_update_a111223p] at hupd
  cases hupd

/-- Source note (`DS--Invariant.tex:2749`): `'a111223p'` is not a steady state of `sysZ` for any
input-output pair `(i, j)`. -/
theorem not_mem_steadyStateSet_sysZ_a111223p (i : boxZ.inVal) (j : boxZ.outVal) :
    mkZ .a .s1 .s1 .s1 .s2 .s2 .s3 .p ∉ (sysZ.steadyStateSet i j : Set ZState) := by
  obtain ⟨a, rfl⟩ : ∃ a : Bool, i = singleBoolVal a :=
    ⟨typeProdSingleEquiv Bool i, (singleBoolVal_typeProdSingleEquiv i).symm⟩
  intro h
  have hupd := ((DiscreteSystem.mem_steadyStateSet sysZ _ _ _).mp h).2
  rw [sysZ_update_mkZ] at hupd
  cases a <;> cases hupd

end Papers.arxiv_1512_00802
