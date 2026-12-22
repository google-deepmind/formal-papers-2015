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

public import Papers.arxiv_1505_04484.Unknot
public import Papers.arxiv_1505_04484.BraidCertificates
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge

/-!
# Examples of sign data for the `sl_2` action

The `sl_2` action of Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov
homology* (`arXiv:1505.04484v1`) treats odd and even nontrivial circles differently (as `V_1` and
`V_1^*`). In `Sl2Action.lean` this parity enters through a sign datum `AnnularSign`, whose fields
are compatibility conditions with the saddles of the cube of resolutions. This module shows that
those conditions can be met on diagrams with crossings, so that the theorems of `Sl2Action.lean`
are not vacuous.

* `braid2PosAnnularSign`: the 2-strand braid `BR[2, {1}]`. Its `0`-smoothing has two concentric
  essential circles, with opposite signs, which merge to one trivial circle. Both the annular
  differential `d_Kh^0` and the raising operator are nonzero here (`braid2Pos_dZeroMat_entry`,
  `braid2Pos_sl2E_entry`).
* `braid3PosAnnularSign`: the 3-strand braid `BR[3, {1, 2}]`, in which every kind of saddle
  constrained by `AnnularSign` occurs.

The case of no crossings is `unknot1AnnularSign` in `Unknot.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

section Witnesses

/-! ### Circle certificates for braid closures -/

/-- A `CircleCert` for a resolution of a braid closure, from an explicit table `ep` of the arc
pairing, a labeling `cid` of the half-edges by circles and a representative `rep` of each
circle. All hypotheses are decidable. -/
private def braidCert {n k : ℕ} (w : BraidWord n) (s : Fin w.length → Bool)
    (ep : Fin (4 * w.length) → Fin (4 * w.length)) (hep : ∀ x, braidEP w x = ep x)
    (cid : Fin (4 * w.length) → Fin k) (rep : Fin k → Fin (4 * w.length))
    (hcid_ep : ∀ x, cid (ep x) = cid x) (hcid_sp : ∀ x, cid (braidSP w s x) = cid x)
    (hcid_rep : ∀ i, cid (rep i) = i)
    (hwalk : ∀ x, walkEdge ep (braidSP w s) (2 * w.length) x (rep (cid x)) = true) :
    CircleCert w.closure.toPDCode s k where
  ep := ep
  sp := braidSP w s
  hep := fun x => (braidEP_eq w x).trans (hep x)
  hsp := braidSP_eq w s
  cid := cid
  rep := rep
  hcid_ep := hcid_ep
  hcid_sp := hcid_sp
  hcid_rep := hcid_rep
  hwalk := hwalk

/-- The winding parity of a circle around the braid axis, computed from a certificate: the number
mod 2 of closing arcs on the circle. -/
private theorem circleEssential_cert_eq {n k : ℕ} (w : BraidWord n)
    (s : Fin w.length → Bool) (cert : CircleCert w.closure.toPDCode s k)
    (x : Fin (4 * w.length)) :
    (braidAnnularCut w).circleEssential s (.inl ⟦x⟧) =
      ∑ h : Fin (4 * w.length),
        if braidIsRay w h = true ∧ cert.cid h = cert.cid x then (1 : ZMod 2) else 0 := by
  have hx : (⟦x⟧ : w.closure.toPDCode.CrossingCircle s) = cert.equiv.symm (cert.cid x) :=
    (cert.equiv.symm_apply_apply ⟦x⟧).symm
  rw [hx, cert.circleEssential_symm]
  refine Finset.sum_congr rfl fun h _ => if_congr ?_ rfl rfl
  rw [mem_braidAnnularCut_rayHalfEdges_iff, and_comm]

/-! ### The braid `BR[2, {1}]` -/

/-- The 1-crossing 2-strand braid `BR[2, {1}]` (`[(0, 1)] : BraidWord 2`), a positive stabilization
of the unknot with two concentric essential circles in its `A`-smoothing merging into a single
trivial circle in its `B`-smoothing. -/
@[expose] def braid2Pos : BraidWord 2 := [(0, 1)]

private abbrev b2c0 : Fin braid2Pos.length := ⟨0, by decide⟩

private theorem b2c0_eq (c : Fin braid2Pos.length) : c = b2c0 :=
  Fin.ext (by have h := c.isLt; change c.val < 1 at h; change c.val = 0; omega)

private theorem braid2Pos_cless : braid2Pos.closure.crossinglessComponentCount = 0 := by
  rw [crossinglessComponentCount_closure_eq]; decide

/-- The `A`-smoothing of the crossing, with two essential circles. -/
private def braid2PosST : Fin braid2Pos.length → Bool := fun _ => true
/-- The `B`-smoothing of the crossing, with one trivial circle. -/
private def braid2PosSF : Fin braid2Pos.length → Bool := fun _ => false

/-- The arc pairing of the closure of `BR[2, {1}]`. -/
private def braid2PosEP : Fin (4 * braid2Pos.length) → Fin (4 * braid2Pos.length)
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩

/-- The `A`-smoothing has two circles. -/
private def braid2PosCertT : CircleCert braid2Pos.closure.toPDCode braid2PosST 2 :=
  braidCert braid2Pos braid2PosST braid2PosEP (by decide)
    (fun x => if x.val < 2 then 0 else 1)
    (fun i => if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)

/-- The `B`-smoothing has one circle. -/
private def braid2PosCertF : CircleCert braid2Pos.closure.toPDCode braid2PosSF 1 :=
  braidCert braid2Pos braid2PosSF braid2PosEP (by decide)
    (fun _ => 0)
    (fun _ => ⟨0, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)

/-- The cube of resolutions has two vertices. -/
private theorem braid2Pos_state_cases (s : Fin braid2Pos.length → Bool) :
    s = braid2PosST ∨ s = braid2PosSF := by
  cases h : s b2c0 with
  | true => left; funext i; rw [b2c0_eq i]; exact h
  | false => right; funext i; rw [b2c0_eq i]; exact h

private theorem braid2Pos_crossing0_zero :
    braid2Pos.closure.toPDCode.crossing b2c0 0 = ⟨0, by decide⟩ := by
  rw [braid2Pos.crossing_closure]; apply Fin.ext; rw [PDCode.crossingSlotEquiv_apply_val]; decide

private theorem braid2Pos_crossing0_two :
    braid2Pos.closure.toPDCode.crossing b2c0 2 = ⟨2, by decide⟩ := by
  rw [braid2Pos.crossing_closure]; apply Fin.ext; rw [PDCode.crossingSlotEquiv_apply_val]; decide

/-- The two circles of the `A`-smoothing through the crossing are distinct. -/
private theorem braid2Pos_c0_ne_c2 :
    (Sum.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧ :
        braid2Pos.closure.toPDCode.ResolvedCircle braid2PosST) ≠
      .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧ := by
  intro heq
  have h1 := congrArg braid2PosCertT.equiv (Sum.inl.inj heq)
  simp only [CircleCert.equiv_mk, braid2Pos_crossing0_zero, braid2Pos_crossing0_two,
    braid2PosCertT] at h1
  exact absurd h1 (by decide)

private theorem braid2Pos_card_circlesAt_T :
    #(braid2Pos.closure.toPDCode.circlesAt braid2PosST b2c0) = 2 :=
  braid2PosCertT.card_circlesAt_eq_two_braid braid2Pos (by decide)

private theorem braid2Pos_card_circlesAt_F :
    #(braid2Pos.closure.toPDCode.circlesAt braid2PosSF b2c0) = 1 :=
  braid2Pos.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two
    (fun j hj => (hj (b2c0_eq j)).elim)
    (by decide : braid2PosST b2c0 ≠ braid2PosSF b2c0) braid2Pos_card_circlesAt_T

/-- The circles of the `A`-smoothing are those through the slots `0` and `2` of the crossing. -/
private theorem braid2Pos_resolvedCircle_T_cases
    (C : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosST) :
    C = .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧ ∨
    C = .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧ := by
  cases C with
  | inr i =>
    have hlt : i.val < 0 := braid2Pos_cless ▸ i.isLt
    exact (Nat.not_lt_zero _ hlt).elim
  | inl C =>
    have hidx : braid2PosCertT.equiv C = 0 ∨ braid2PosCertT.equiv C = 1 := by
      rcases braid2PosCertT.equiv C with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · left; rfl
      · right; rfl
    rcases hidx with h0 | h1
    · left; congr 1
      apply braid2PosCertT.equiv.injective
      rw [h0, CircleCert.equiv_mk, braid2Pos_crossing0_zero]
      rfl
    · right; congr 1
      apply braid2PosCertT.equiv.injective
      rw [h1, CircleCert.equiv_mk, braid2Pos_crossing0_two]
      rfl

/-- The `B`-smoothing has a single circle. -/
private theorem braid2Pos_resolvedCircle_F_eq
    (C : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosSF) :
    C = .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧ := by
  cases C with
  | inr i =>
    have hlt : i.val < 0 := braid2Pos_cless ▸ i.isLt
    exact (Nat.not_lt_zero _ hlt).elim
  | inl C =>
    congr 1
    apply braid2PosCertF.equiv.injective
    exact Subsingleton.elim _ _

/-- Both circles of the `A`-smoothing are essential. -/
private theorem braid2Pos_ess_T (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    (braidAnnularCut braid2Pos).circleEssential braid2PosST
      (.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 i⟧) = 1 := by
  rw [circleEssential_cert_eq braid2Pos braid2PosST braid2PosCertT]
  rcases hi with rfl | rfl
  · rw [braid2Pos_crossing0_zero]; decide
  · rw [braid2Pos_crossing0_two]; decide

/-- The circle of the `B`-smoothing is trivial. -/
private theorem braid2Pos_ess_F :
    (braidAnnularCut braid2Pos).circleEssential braid2PosSF
      (.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧) = 0 := by
  rw [circleEssential_cert_eq braid2Pos braid2PosSF braid2PosCertF, braid2Pos_crossing0_zero]
  decide

/-- Sign data for `BR[2, {1}]`: the two concentric essential circles of the `A`-smoothing have
the signs `+1` and `-1`, and the trivial circle of the `B`-smoothing has the sign `+1`. The only
saddle merges the two essential circles, so the condition that matters is
`sign_merge_ess_ess`. -/
def braid2PosAnnularSign :
    AnnularSign (D := braid2Pos.closure) (braidAnnularCut braid2Pos) where
  sign s C :=
    if s b2c0 = true ∧ C = .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧ then -1 else 1
  sign_sq s C := by split_ifs <;> norm_num
  sign_saddle_unchanged := by
    intro s t c _ _ C hC0 hC2
    have hc : c = b2c0 := b2c0_eq c
    subst hc
    rcases braid2Pos_state_cases s with rfl | rfl
    · rcases braid2Pos_resolvedCircle_T_cases C with rfl | rfl
      · exact (hC0 rfl).elim
      · exact (hC2 rfl).elim
    · exact (hC0 (braid2Pos_resolvedCircle_F_eq C)).elim
  sign_merge_ess_triv := by
    intro s t c _ _ hs
    have hc : c = b2c0 := b2c0_eq c
    subst hc
    rcases braid2Pos_state_cases s with rfl | rfl
    · refine ⟨fun _ h2 => ?_, fun h0 _ => ?_⟩
      · rw [braid2Pos_ess_T 2 (Or.inr rfl)] at h2; exact absurd h2 (by decide)
      · rw [braid2Pos_ess_T 0 (Or.inl rfl)] at h0; exact absurd h0 (by decide)
    · rw [braid2Pos_card_circlesAt_F] at hs; exact absurd hs (by decide)
  sign_merge_ess_ess := by
    intro s t c _ _ hs _ _
    have hc : c = b2c0 := b2c0_eq c
    subst hc
    rcases braid2Pos_state_cases s with rfl | rfl
    · have hT : braid2PosST b2c0 = true := rfl
      rw [ite_eq_right (fun h => braid2Pos_c0_ne_c2 h.right), ite_eq_left ⟨hT, rfl⟩]
      norm_num
    · rw [braid2Pos_card_circlesAt_F] at hs; exact absurd hs (by decide)

/-- The `A`-smoothing enhanced state `(v_+, v_-)` on `BR[2, {1}]` (annular degree `0`). -/
def braid2PosStateApm : braid2Pos.closure.toPDCode.EnhancedState :=
  ⟨braid2PosST, fun C => decide (C = .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧)⟩

/-- The `A`-smoothing enhanced state `(v_-, v_-)` on `BR[2, {1}]` (annular degree `-2`). -/
def braid2PosStateAmm : braid2Pos.closure.toPDCode.EnhancedState :=
  ⟨braid2PosST, fun _ => true⟩

/-- The `B`-smoothing enhanced state `v_-` on `BR[2, {1}]` (annular degree `0`). -/
def braid2PosStateBm : braid2Pos.closure.toPDCode.EnhancedState :=
  ⟨braid2PosSF, fun _ => true⟩

/-- The state `(v_+, v_-)` of the `A`-smoothing has annular degree `0`. -/
private theorem braid2Pos_aDeg_Apm :
    (braidAnnularCut braid2Pos).enhancedAnnularDegree braid2PosStateApm = 0 := by
  have huniv : (Finset.univ : Finset (braid2Pos.closure.toPDCode.ResolvedCircle braid2PosST)) =
      {.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧,
        .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧} := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact braid2Pos_resolvedCircle_T_cases C
  unfold AnnularCut.enhancedAnnularDegree AnnularCut.labelingAnnularDegree braid2PosStateApm
  dsimp only
  rw [huniv, Finset.sum_pair braid2Pos_c0_ne_c2]
  simp only [braid2Pos_ess_T 0 (Or.inl rfl), braid2Pos_ess_T 2 (Or.inr rfl),
    AnnularCut.circleWeightVal, ↓reduceIte, decide_eq_true_eq, braid2Pos_c0_ne_c2]
  decide

/-- The state `v_-` of the `B`-smoothing has annular degree `0`: its circle is trivial. -/
private theorem braid2Pos_aDeg_Bm :
    (braidAnnularCut braid2Pos).enhancedAnnularDegree braid2PosStateBm = 0 := by
  unfold AnnularCut.enhancedAnnularDegree AnnularCut.labelingAnnularDegree braid2PosStateBm
  dsimp only
  rw [Finset.sum_eq_single (.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧)]
  · rw [braid2Pos_ess_F]; rfl
  · intro C _ hne; exact (hne (braid2Pos_resolvedCircle_F_eq C)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The differential `d_Kh^0` is not zero on `BR[2, {1}]`: its entry from `(v_+, v_-)` in the
`A`-smoothing to `v_-` in the `B`-smoothing is `1`. Both states have annular degree `0`, and the
saddle merges the two essential circles into the trivial circle. -/
theorem braid2Pos_dZeroMat_entry (K : Type) [CommRing K] :
    dZeroMat (braidAnnularCut braid2Pos) K braid2Pos.isPlanar_closure
      braid2PosStateBm braid2PosStateApm = 1 := by
  -- Unfold the entry of `dZeroMat`.
  change (if (braidAnnularCut braid2Pos).enhancedAnnularDegree braid2PosStateBm =
      (braidAnnularCut braid2Pos).enhancedAnnularDegree braid2PosStateApm then
    khovanovMatrix braid2Pos.closure braid2Pos.isPlanar_closure K
      braid2PosStateBm braid2PosStateApm else 0) = 1
  rw [braid2Pos_aDeg_Apm, braid2Pos_aDeg_Bm, ite_eq_left rfl]
  let lA : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosST → Bool :=
    fun C => decide (C = .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧)
  let lB : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosSF → Bool := fun _ => true
  have hc0 : braid2PosST b2c0 = true := rfl
  have hc1 : braid2PosSF b2c0 = false := rfl
  have hkh := khovanovMatrix_apply_edge braid2Pos.closure braid2Pos.isPlanar_closure K
    (s₁ := braid2PosST) (s₂ := braid2PosSF) lA lB (c := b2c0) hc0 hc1
    (fun k hk => (hk (b2c0_eq k)).elim)
  -- Unfold the two states.
  change khovanovMatrix braid2Pos.closure braid2Pos.isPlanar_closure K
    ⟨braid2PosSF, lB⟩ ⟨braid2PosST, lA⟩ = 1
  rw [hkh]
  have hcnt : #{b : Fin braid2Pos.length | braid2PosST b = false ∧ b < b2c0} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _; simp [braid2PosST]
  rw [hcnt, pow_zero, one_zsmul]
  rw [PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ braid2Pos_card_circlesAt_T,
    AlgHom.toLinearMap_apply, PDCode.resolutionMergeMap_circleBasis]
  have hl0 : lA (.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧) = false :=
    decide_eq_false braid2Pos_c0_ne_c2
  have hl2 : lA (.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧) = true := decide_eq_true rfl
  have hbasis : ∀ (l : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosSF → Bool),
      l (.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧) = true →
      (Khovanov.circleBasis K (braid2Pos.closure.toPDCode.ResolvedCircle braid2PosSF)).repr
        (Khovanov.circleBasis K _ l) lB = 1 := by
    intro l hl
    have hleq : l = lB := by
      funext C; rw [braid2Pos_resolvedCircle_F_eq C, hl]
    rw [hleq, Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [ite_eq_right (by rw [hl0]; decide)]
  exact hbasis _ (decide_eq_true
    ⟨.inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧, braid2Pos_resolvedCircle_F_eq _, hl2⟩)

/-- The raising operator is not zero on `BR[2, {1}]`: the entry of `sl2E` from `(v_-, v_-)` to
`(v_+, v_-)` in the `A`-smoothing is `1`, the sign of the first circle. -/
theorem braid2Pos_sl2E_entry (K : Type) [CommRing K] :
    sl2E (braidAnnularCut braid2Pos) K braid2PosAnnularSign
      braid2PosStateApm braid2PosStateAmm = 1 := by
  dsimp only [sl2E, Matrix.of_apply, braid2PosStateApm, braid2PosStateAmm]
  simp only [↓reduceDIte]
  let C₀ : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosST :=
    .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 0⟧
  let C₂ : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosST :=
    .inl ⟦braid2Pos.closure.toPDCode.crossing b2c0 2⟧
  have hne : C₀ ≠ C₂ := braid2Pos_c0_ne_c2
  rw [Finset.sum_eq_single C₀]
  · have hupd : (fun C : braid2Pos.closure.toPDCode.ResolvedCircle braid2PosST =>
          decide (C = C₂)) = Function.update (fun _ => true) C₀ false := by
      funext C
      rcases braid2Pos_resolvedCircle_T_cases C with rfl | rfl
      · change decide (C₀ = C₂) = Function.update (fun _ => true) C₀ false C₀ -- fold C₀, C₂
        rw [decide_eq_false hne, Function.update_self]
      · change decide (C₂ = C₂) = Function.update (fun _ => true) C₀ false C₂ -- fold C₂
        rw [decide_eq_true rfl, Function.update_of_ne (Ne.symm hne)]
    have hess : (braidAnnularCut braid2Pos).circleEssential braid2PosST C₀ = 1 :=
      braid2Pos_ess_T 0 (Or.inl rfl)
    have hsgn : braid2PosAnnularSign.sign braid2PosST C₀ = 1 := by
      dsimp only [braid2PosAnnularSign]
      exact ite_eq_right (fun h => hne h.right)
    rw [ite_eq_left ⟨hess, trivial, hupd⟩, hsgn, Int.cast_one]
  · intro C _ hCne
    rcases braid2Pos_resolvedCircle_T_cases C with rfl | rfl
    · exact (hCne rfl).elim
    · rw [ite_eq_right]
      rintro ⟨_, _, heq⟩
      have h0 := congrFun heq C₂
      change decide (C₂ = C₂) = Function.update (fun _ => true) C₂ false C₂ at h0 -- fold C₂
      rw [decide_eq_true rfl, Function.update_self] at h0
      exact absurd h0 (by decide)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### The braid `BR[3, {1, 2}]` -/

/-- The 2-crossing 3-strand braid `BR[3, {1, 2}]` (`[(0, 1), (1, 1)] : BraidWord 3`). In its cube
of resolutions every kind of saddle constrained by `AnnularSign` occurs. -/
@[expose] def braid3Pos : BraidWord 3 := [(0, 1), (1, 1)]

private abbrev b3c0 : Fin braid3Pos.length := ⟨0, by decide⟩
private abbrev b3c1 : Fin braid3Pos.length := ⟨1, by decide⟩

private theorem b3c_cases (c : Fin braid3Pos.length) : c = b3c0 ∨ c = b3c1 := by
  have h := c.isLt; change c.val < 2 at h
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with h0 | h1
  · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
  · right; exact Fin.ext h1

/-- The four resolutions `TT`, `FT`, `TF`, `FF`: the two letters record the smoothings of the
crossings `0` and `1`, with `T` for the `A`-smoothing. -/
private def braid3PosTT : Fin braid3Pos.length → Bool := fun _ => true
private def braid3PosFT : Fin braid3Pos.length → Bool := fun i => decide (i = b3c1)
private def braid3PosTF : Fin braid3Pos.length → Bool := fun i => decide (i = b3c0)
private def braid3PosFF : Fin braid3Pos.length → Bool := fun _ => false

/-- The cube of resolutions has four vertices. -/
private theorem braid3Pos_state_cases (s : Fin braid3Pos.length → Bool) :
    s = braid3PosTT ∨ s = braid3PosFT ∨ s = braid3PosTF ∨ s = braid3PosFF := by
  cases h0 : s b3c0 <;> cases h1 : s b3c1
  · right; right; right; funext i; rcases b3c_cases i with rfl | rfl <;> assumption
  · right; left; funext i; rcases b3c_cases i with rfl | rfl
    · exact h0
    · exact h1
  · right; right; left; funext i; rcases b3c_cases i with rfl | rfl
    · exact h0
    · exact h1
  · left; funext i; rcases b3c_cases i with rfl | rfl <;> assumption

/-- The arc pairing of the closure of `BR[3, {1, 2}]`. -/
private def braid3PosEP : Fin (4 * braid3Pos.length) → Fin (4 * braid3Pos.length)
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨7, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨1, by decide⟩

/-- The resolution `TT` has three circles. -/
private def braid3PosCertTT : CircleCert braid3Pos.closure.toPDCode braid3PosTT 3 :=
  braidCert braid3Pos braid3PosTT braid3PosEP (by decide)
    (fun x => if x.val = 2 ∨ x.val = 3 then 1 else if x.val = 4 ∨ x.val = 5 then 2 else 0)
    (fun i => if i = 0 then ⟨0, by decide⟩ else if i = 1 then ⟨2, by decide⟩ else ⟨4, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)

/-- The resolution `FT` has two circles. -/
private def braid3PosCertFT : CircleCert braid3Pos.closure.toPDCode braid3PosFT 2 :=
  braidCert braid3Pos braid3PosFT braid3PosEP (by decide)
    (fun x => if x.val = 4 ∨ x.val = 5 then 1 else 0)
    (fun i => if i = 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)

/-- The resolution `TF` has two circles. -/
private def braid3PosCertTF : CircleCert braid3Pos.closure.toPDCode braid3PosTF 2 :=
  braidCert braid3Pos braid3PosTF braid3PosEP (by decide)
    (fun x => if x.val = 2 ∨ x.val = 3 then 1 else 0)
    (fun i => if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)

/-- The resolution `FF` has one circle. -/
private def braid3PosCertFF : CircleCert braid3Pos.closure.toPDCode braid3PosFF 1 :=
  braidCert braid3Pos braid3PosFF braid3PosEP (by decide)
    (fun _ => 0)
    (fun _ => ⟨0, by decide⟩)
    (by decide) (by decide) (by decide) (by decide)

private theorem braid3Pos_crossing_val (c : Fin braid3Pos.length) (sl : Fin 4) :
    braid3Pos.closure.toPDCode.crossing c sl = ⟨sl.val + 4 * c.val, by omega⟩ := by
  rw [braid3Pos.crossing_closure]; apply Fin.ext; exact PDCode.crossingSlotEquiv_apply_val c sl

private theorem braid3Pos_card_TT (c : Fin braid3Pos.length) :
    #(braid3Pos.closure.toPDCode.circlesAt braid3PosTT c) = 2 := by
  rcases b3c_cases c with rfl | rfl
  · exact braid3PosCertTT.card_circlesAt_eq_two_braid braid3Pos (by decide)
  · exact braid3PosCertTT.card_circlesAt_eq_two_braid braid3Pos (by decide)

private theorem braid3Pos_card_FT_0 :
    #(braid3Pos.closure.toPDCode.circlesAt braid3PosFT b3c0) = 1 :=
  braid3Pos.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two
    (fun j hj => by
      rcases b3c_cases j with rfl | rfl
      · exact (hj rfl).elim
      · rfl)
    (by decide : braid3PosTT b3c0 ≠ braid3PosFT b3c0) (braid3Pos_card_TT b3c0)

private theorem braid3Pos_card_TF_1 :
    #(braid3Pos.closure.toPDCode.circlesAt braid3PosTF b3c1) = 1 :=
  braid3Pos.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two
    (fun j hj => by
      rcases b3c_cases j with rfl | rfl
      · rfl
      · exact (hj rfl).elim)
    (by decide : braid3PosTT b3c1 ≠ braid3PosTF b3c1) (braid3Pos_card_TT b3c1)

private theorem braid3Pos_card_FT_1 :
    #(braid3Pos.closure.toPDCode.circlesAt braid3PosFT b3c1) = 2 :=
  braid3PosCertFT.card_circlesAt_eq_two_braid braid3Pos (by decide)

private theorem braid3Pos_card_TF_0 :
    #(braid3Pos.closure.toPDCode.circlesAt braid3PosTF b3c0) = 2 :=
  braid3PosCertTF.card_circlesAt_eq_two_braid braid3Pos (by decide)

private theorem braid3Pos_card_FF (c : Fin braid3Pos.length) :
    #(braid3Pos.closure.toPDCode.circlesAt braid3PosFF c) = 1 := by
  rcases b3c_cases c with rfl | rfl
  · exact braid3Pos.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two
      (fun j hj => by
        rcases b3c_cases j with rfl | rfl
        · exact (hj rfl).elim
        · rfl)
      (by decide : braid3PosTF b3c0 ≠ braid3PosFF b3c0) braid3Pos_card_TF_0
  · exact braid3Pos.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two
      (fun j hj => by
        rcases b3c_cases j with rfl | rfl
        · rfl
        · exact (hj rfl).elim)
      (by decide : braid3PosFT b3c1 ≠ braid3PosFF b3c1) braid3Pos_card_FT_1

/-- In the resolution `TT`, the middle circle passes through both crossings. -/
private theorem braid3Pos_c00_eq_c12_TT :
    (⟦braid3Pos.closure.toPDCode.crossing b3c1 2⟧ :
        braid3Pos.closure.toPDCode.CrossingCircle braid3PosTT) =
      ⟦braid3Pos.closure.toPDCode.crossing b3c0 0⟧ := by
  apply braid3PosCertTT.equiv.injective
  simp only [CircleCert.equiv_mk, braid3Pos_crossing_val, braid3PosCertTT]
  decide

private theorem braid3Pos_c02_ne_c00_TT :
    (⟦braid3Pos.closure.toPDCode.crossing b3c0 2⟧ :
        braid3Pos.closure.toPDCode.CrossingCircle braid3PosTT) ≠
      ⟦braid3Pos.closure.toPDCode.crossing b3c0 0⟧ := by
  intro h
  have h1 := congrArg braid3PosCertTT.equiv h
  simp only [CircleCert.equiv_mk, braid3Pos_crossing_val, braid3PosCertTT] at h1
  exact absurd h1 (by decide)

private theorem braid3Pos_c10_ne_c00_TT :
    (⟦braid3Pos.closure.toPDCode.crossing b3c1 0⟧ :
        braid3Pos.closure.toPDCode.CrossingCircle braid3PosTT) ≠
      ⟦braid3Pos.closure.toPDCode.crossing b3c0 0⟧ := by
  intro h
  have h1 := congrArg braid3PosCertTT.equiv h
  simp only [CircleCert.equiv_mk, braid3Pos_crossing_val, braid3PosCertTT] at h1
  exact absurd h1 (by decide)

/-- All three circles of the all-`A` smoothing are essential. -/
private theorem braid3Pos_ess_TT (x : Fin (4 * braid3Pos.length)) :
    (braidAnnularCut braid3Pos).circleEssential braid3PosTT (.inl ⟦x⟧) = 1 := by
  rw [circleEssential_cert_eq braid3Pos braid3PosTT braid3PosCertTT]
  revert x
  decide

/-- Sign data for `BR[3, {1, 2}]`: the sign `-1` on the middle one of the three essential circles
of the all-`A` smoothing `TT`, and `+1` on every other circle of every resolution. All the
conditions of `AnnularSign` occur on this diagram: `sign_saddle_unchanged` for the circle away
from each saddle, `sign_merge_ess_ess` on the edges `TT → FT` (crossing `0`) and `TT → TF`
(crossing `1`), and both cases of `sign_merge_ess_triv` on the edges `FT → FF` (crossing `1`) and
`TF → FF` (crossing `0`). -/
def braid3PosAnnularSign :
    AnnularSign (D := braid3Pos.closure) (braidAnnularCut braid3Pos) where
  sign s C :=
    if h : s = braid3PosTT then
      if h ▸ C = .inl ⟦braid3Pos.closure.toPDCode.crossing b3c0 0⟧ then -1 else 1
    else 1
  sign_sq s C := by split_ifs <;> norm_num
  sign_saddle_unchanged := by
    intro s t c _ ht C hC0 hC2
    have ht_ne : t ≠ braid3PosTT := by
      rintro rfl; rw [braid3Pos_card_TT c] at ht; exact absurd ht (by decide)
    rw [dite_eq_right ht_ne]
    by_cases hs : s = braid3PosTT
    · subst hs; rw [dite_eq_left rfl]
      have hne : C ≠ .inl ⟦braid3Pos.closure.toPDCode.crossing b3c0 0⟧ := by
        rcases b3c_cases c with rfl | rfl
        · exact hC0
        · rw [← braid3Pos_c00_eq_c12_TT]; exact hC2
      exact (ite_eq_right hne).symm
    · rw [dite_eq_right hs]
  sign_merge_ess_triv := by
    intro s t c _ hne hs
    dsimp only
    have ht_ne : t ≠ braid3PosTT := by
      rintro rfl
      have h1 := braid3Pos.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two
        (by assumption) hne hs
      rw [braid3Pos_card_TT c] at h1; exact absurd h1 (by decide)
    simp only [ht_ne, ↓reduceDIte]
    rcases braid3Pos_state_cases s with rfl | rfl | rfl | rfl
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      exact ⟨fun _ h2 => absurd ((braid3Pos_ess_TT _).symm.trans h2) h10,
        fun h0 _ => absurd ((braid3Pos_ess_TT _).symm.trans h0) h10⟩
    · have hneTT : braid3PosFT ≠ braid3PosTT := fun h => by
        have := congrFun h b3c0; exact absurd this (by decide)
      simp [hneTT]
    · have hneTT : braid3PosTF ≠ braid3PosTT := fun h => by
        have := congrFun h b3c1; exact absurd this (by decide)
      simp [hneTT]
    · rw [braid3Pos_card_FF c] at hs; exact absurd hs (by decide)
  sign_merge_ess_ess := by
    intro s t c _ _ hs
    dsimp only
    intro h0 h2
    rcases braid3Pos_state_cases s with rfl | rfl | rfl | rfl
    · simp only [↓reduceDIte]
      rcases b3c_cases c with rfl | rfl
      · have hne : (Sum.inl ⟦braid3Pos.closure.toPDCode.crossing b3c0 2⟧ :
            braid3Pos.closure.toPDCode.ResolvedCircle braid3PosTT) ≠
            .inl ⟦braid3Pos.closure.toPDCode.crossing b3c0 0⟧ :=
          fun h => braid3Pos_c02_ne_c00_TT (Sum.inl.inj h)
        rw [ite_eq_left rfl, ite_eq_right hne]; norm_num
      · have hne : (Sum.inl ⟦braid3Pos.closure.toPDCode.crossing b3c1 0⟧ :
            braid3Pos.closure.toPDCode.ResolvedCircle braid3PosTT) ≠
            .inl ⟦braid3Pos.closure.toPDCode.crossing b3c0 0⟧ :=
          fun h => braid3Pos_c10_ne_c00_TT (Sum.inl.inj h)
        rw [ite_eq_right hne, ite_eq_left (congrArg Sum.inl braid3Pos_c00_eq_c12_TT)]; norm_num
    · rcases b3c_cases c with rfl | rfl
      · rw [braid3Pos_card_FT_0] at hs; exact absurd hs (by decide)
      · rw [braid3Pos_crossing_val, circleEssential_cert_eq braid3Pos braid3PosFT
          braid3PosCertFT] at h2; exact absurd h2 (by decide)
    · rcases b3c_cases c with rfl | rfl
      · rw [braid3Pos_crossing_val, circleEssential_cert_eq braid3Pos braid3PosTF
          braid3PosCertTF] at h0; exact absurd h0 (by decide)
      · rw [braid3Pos_card_TF_1] at hs; exact absurd hs (by decide)
    · rw [braid3Pos_card_FF c] at hs; exact absurd hs (by decide)

end Witnesses

end Papers.arxiv_1505_04484
