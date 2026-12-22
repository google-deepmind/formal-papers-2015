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

public import Papers.arxiv_1505_04484.BraidR3Ports
public import Papers.arxiv_1505_04484.BraidR3Reduce
import Mathlib.Tactic.Ring

/-!
# The braid relation: matching the two reduced complexes

This module proves that the complex `braidAnnularDeformedComplex w K`, with differential
`d_Kh^0 + β d_Kh^{-2}`, has the same homotopy type for the words
`wL = σ_i σ_j σ_i v` and `wR = σ_j σ_i σ_j v`, where `j = i + 1`. This is the invariance of the
complex under the third Reidemeister move, in the form needed for closed braids (Lemma 1.1).

## The argument

The proof follows Bar-Natan's proof of invariance of Khovanov homology under the third
Reidemeister move. The module `BraidR3Reduce` cancels, on each side, the three vertices of the
cube over the first three crossings which involve the small circle. What remains is a complex
`r3PosDiff` whose basis consists of the enhanced states at five of the eight local resolutions,
and whose differential has, besides the components of the original differential, one induced
component (a Schur complement) for each pair of edges through the cancelled vertices.

The two reduced complexes are isomorphic, by an isomorphism with all signs `+1`:

* `r3PosSwapState` matches the five local resolutions on the left with those on the right. It
  fixes `(t, t, t)` and exchanges `(t, f, t)` with `(t, t, f)` and `(t, f, f)` with `(f, f, t)`.
  The corresponding resolutions of the two diagrams are isotopic tangles inside the disc
  containing the three crossings, and coincide outside it.
* For a pair of corresponding resolutions the circles are matched by
  `r3PortResolvedCircleEquiv`, which follows the arcs through the six boundary points of the
  disc (`r3PosPortMatch`). This gives the bijection `r3PosBasisEquiv` of enhanced states, which
  preserves the tridegree `(s, q, a)`.
* The bijection commutes with the reduced differentials (`r3PosDiff_eq`). An edge at a crossing
  of `v` corresponds to the same edge on the other side. An edge at one of the three crossings
  corresponds either to an edge at another of the three crossings, or to an induced component:
  the induced component on the left corresponds to an edge on the right, and conversely. In each
  case the two components are the same saddle between matched circles.

## Main result

* `braidAnnularDeformedComplexR3PosHomotopyEquiv`: the homotopy equivalence between the complexes
  of `σ_i σ_j σ_i v` and `σ_j σ_i σ_j v`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

section BraidRelation

/-- At the three positive crossings the smoothing chosen by a resolution `s` is `s` itself. -/
private lemma r3Pos_smoothingChoice_eq {n : ℕ} {w : BraidWord n} [NeZero w.length]
    (spec : R3BigonSpec w true) (s : Fin w.length → Bool) :
    w.closure.toPDCode.smoothingChoice s 0 = s 0 ∧
    w.closure.toPDCode.smoothingChoice s 1 = s 1 ∧
    w.closure.toPDCode.smoothingChoice s 2 = s 2 := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : s 0
    · rw [PDCode.smoothingChoice_of_false _ h, spec.h0]; rfl
    · rw [PDCode.smoothingChoice_of_true _ h, spec.h0]
  · cases h : s 1
    · rw [PDCode.smoothingChoice_of_false _ h, spec.h1]; rfl
    · rw [PDCode.smoothingChoice_of_true _ h, spec.h1]
  · cases h : s 2
    · rw [PDCode.smoothingChoice_of_false _ h, spec.h2]; rfl
    · rw [PDCode.smoothingChoice_of_true _ h, spec.h2]

/-! ### The bijection between the surviving enhanced states -/

/-- The matching of the arcs inside the disc, for a surviving resolution `sL` of `r3WordL` and
the resolution `r3PosSwapState sL` of `r3WordR`, one case for each of the five surviving local
resolutions. -/
private def r3PosPortMatch {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (v : BraidWord n)
    (sL : Fin (r3WordL i j 1 v).length → Bool)
    (hsurv : ¬(sL 0 = false ∧ sL 1 = true ∧ sL 2 = true) ∧
             ¬(sL 0 = false ∧ sL 1 = true ∧ sL 2 = false) ∧
             ¬(sL 0 = false ∧ sL 1 = false ∧ sL 2 = false)) :
    R3PortMatch hij 1 v sL (r3PosSwapState sL) := by
  obtain ⟨hL0, hL1, hL2⟩ := r3Pos_smoothingChoice_eq (r3BigonSpecL hij 1 v) sL
  obtain ⟨hR0, hR1, hR2⟩ := r3Pos_smoothingChoice_eq (r3BigonSpecR hij 1 v) (r3PosSwapState sL)
  match h0 : sL 0, h1 : sL 1, h2 : sL 2 with
  | true, true, true =>
    exact r3MatchS1 hij 1 v (fun _ => rfl)
      (by rw [hL0, h0]) (by rw [hL1, h1]) (by rw [hL2, h2])
      (by rw [hR0, r3PosSwapState_0, h0, h1, h2]; rfl)
      (by rw [hR1, r3PosSwapState_1, h0, h1, h2]; rfl)
      (by rw [hR2, r3PosSwapState_2, h0, h1, h2]; rfl)
  | true, false, true =>
    exact r3MatchS3 hij 1 v (fun _ => rfl)
      (by rw [hL0, h0]) (by rw [hL1, h1]) (by rw [hL2, h2])
      (by rw [hR0, r3PosSwapState_0, h0, h1, h2]; rfl)
      (by rw [hR1, r3PosSwapState_1, h0, h1, h2]; rfl)
      (by rw [hR2, r3PosSwapState_2, h0, h1, h2]; rfl)
  | true, true, false =>
    exact r3MatchS4 hij 1 v (fun _ => rfl)
      (by rw [hL0, h0]) (by rw [hL1, h1]) (by rw [hL2, h2])
      (by rw [hR0, r3PosSwapState_0, h0, h1, h2]; rfl)
      (by rw [hR1, r3PosSwapState_1, h0, h1, h2]; rfl)
      (by rw [hR2, r3PosSwapState_2, h0, h1, h2]; rfl)
  | true, false, false =>
    exact r3MatchS5 hij 1 v (fun _ => rfl)
      (by rw [hL0, h0]) (by rw [hL1, h1]) (by rw [hL2, h2])
      (by rw [hR0, r3PosSwapState_0, h0, h1, h2]; rfl)
      (by rw [hR1, r3PosSwapState_1, h0, h1, h2]; rfl)
      (by rw [hR2, r3PosSwapState_2, h0, h1, h2]; rfl)
  | false, false, true =>
    exact r3MatchS6 hij 1 v (fun _ => rfl)
      (by rw [hL0, h0]) (by rw [hL1, h1]) (by rw [hL2, h2])
      (by rw [hR0, r3PosSwapState_0, h0, h1, h2]; rfl)
      (by rw [hR1, r3PosSwapState_1, h0, h1, h2]; rfl)
      (by rw [hR2, r3PosSwapState_2, h0, h1, h2]; rfl)
  | false, true, true => exact (hsurv.left ⟨h0, h1, h2⟩).elim
  | false, true, false => exact (hsurv.right.left ⟨h0, h1, h2⟩).elim
  | false, false, false => exact (hsurv.right.right ⟨h0, h1, h2⟩).elim

/-- The boundary points reached from the three crossings in the matching `r3PosPortMatch`, at the
local resolution `(t, t, t)`. -/
private lemma r3PosPortMatch_toPort_S1 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL : Fin (r3WordL i j 1 v).length → Bool}
    (hsurv) (h0 : sL 0 = true) (h1 : sL 1 = true) (h2 : sL 2 = true) :
    let M := r3PosPortMatch hij v sL hsurv
    M.toPortL (1, 0) = M.toPortR (2, 0) ∧ M.toPortL (1, 2) = M.toPortR (2, 2) ∧
    M.toPortL (2, 0) = M.toPortR (1, 0) ∧ M.toPortL (2, 2) = M.toPortR (1, 2) := by
  dsimp only; unfold r3PosPortMatch; split <;> first | exact r3MatchS1_ports .. | simp_all

/-- The boundary points reached from the three crossings in the matching `r3PosPortMatch`, at the
local resolution `(t, f, t)`. -/
private lemma r3PosPortMatch_toPort_S3 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL : Fin (r3WordL i j 1 v).length → Bool}
    (hsurv) (h0 : sL 0 = true) (h1 : sL 1 = false) (h2 : sL 2 = true) :
    let M := r3PosPortMatch hij v sL hsurv
    M.toPortL (1, 0) = M.toPortR (2, 0) ∧ M.toPortL (1, 2) = M.toPortR (2, 2) ∧
    M.toPortL (0, 0) = M.toPortR (1, 0) ∧ M.toPortL (0, 2) = M.toPortR (1, 2) ∧
    M.toPortL (2, 0) = 4 ∧ M.toPortL (2, 2) = 0 := by
  dsimp only; unfold r3PosPortMatch; split <;> first | exact r3MatchS3_ports .. | simp_all

/-- The boundary points reached from the three crossings in the matching `r3PosPortMatch`, at the
local resolution `(t, t, f)`. -/
private lemma r3PosPortMatch_toPort_S4 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL : Fin (r3WordL i j 1 v).length → Bool}
    (hsurv) (h0 : sL 0 = true) (h1 : sL 1 = true) (h2 : sL 2 = false) :
    let M := r3PosPortMatch hij v sL hsurv
    M.toPortL (2, 0) = M.toPortR (1, 0) ∧ M.toPortL (2, 2) = M.toPortR (1, 2) ∧
    M.toPortL (1, 0) = M.toPortR (0, 0) ∧ M.toPortL (1, 2) = M.toPortR (0, 2) ∧
    M.toPortR (2, 0) = 2 ∧ M.toPortR (2, 2) = 3 ∧ M.toPortR (r3PortCoordR 4) = 3 := by
  dsimp only; unfold r3PosPortMatch; split <;> first | exact r3MatchS4_ports .. | simp_all

/-- The boundary points reached from the three crossings in the matching `r3PosPortMatch`, at the
local resolution `(t, f, f)`. -/
private lemma r3PosPortMatch_toPort_S5 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL : Fin (r3WordL i j 1 v).length → Bool}
    (hsurv) (h0 : sL 0 = true) (h1 : sL 1 = false) (h2 : sL 2 = false) :
    let M := r3PosPortMatch hij v sL hsurv
    M.toPortL (1, 0) = M.toPortR (0, 0) ∧ M.toPortL (1, 2) = M.toPortR (0, 2) ∧
    M.toPortL (2, 0) = M.toPortR (1, 0) ∧ M.toPortL (2, 2) = M.toPortR (1, 2) := by
  dsimp only; unfold r3PosPortMatch; split <;> first | exact r3MatchS5_ports .. | simp_all

/-- The boundary points reached from the three crossings in the matching `r3PosPortMatch`, at the
local resolution `(f, f, t)`. -/
private lemma r3PosPortMatch_toPort_S6 {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL : Fin (r3WordL i j 1 v).length → Bool}
    (hsurv) (h0 : sL 0 = false) (h1 : sL 1 = false) (h2 : sL 2 = true) :
    let M := r3PosPortMatch hij v sL hsurv
    M.toPortL (0, 0) = M.toPortR (1, 0) ∧ M.toPortL (0, 2) = M.toPortR (1, 2) ∧
    M.toPortL (1, 0) = M.toPortR (2, 0) ∧ M.toPortL (1, 2) = M.toPortR (2, 2) := by
  dsimp only; unfold r3PosPortMatch; split <;> first | exact r3MatchS6_ports .. | simp_all

/-- The bijection between the surviving enhanced states of `r3WordL` and of `r3WordR`: the
resolution changes by `r3PosSwapState`, and the labels are transported along
`r3PortResolvedCircleEquiv`. -/
private def r3PosBasisEquiv {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (v : BraidWord n) :
    r3PosR2 (r3WordL i j 1 v) ≃ r3PosR2 (r3WordR i j 1 v) where
  toFun rL :=
    let M := r3PosPortMatch hij v rL.val.fst rL.property
    let e := r3PortResolvedCircleEquiv M
    ⟨⟨r3PosSwapState rL.val.fst, rL.val.snd ∘ e.symm⟩, r3PosSwapState_surv rL.property⟩
  invFun rR :=
    let sL := r3PosSwapState rR.val.fst
    have hsurvL := r3PosSwapState_surv rR.property
    let M := r3PosPortMatch hij v sL hsurvL
    let e := r3PortResolvedCircleEquiv M
    have hs : r3PosSwapState sL = rR.val.fst := r3PosSwapState_invol rR.val.fst
    ⟨⟨sL, fun C => rR.val.snd (cast (congrArg (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle hs)
      (e C))⟩, hsurvL⟩
  left_inv rL := by
    rcases rL with ⟨⟨sL, lL⟩, hsurv⟩
    apply Subtype.ext
    have hinv : r3PosSwapState (r3PosSwapState sL) = sL := r3PosSwapState_invol sL
    refine Sigma.ext hinv ?_
    refine Function.hfunext (congrArg (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle hinv)
      fun C₁ C₂ hC => heq_of_eq ?_
    have haux : ∀ {sa sb : Fin (r3WordL i j 1 v).length → Bool} (hEq : sa = sb)
        (hsa : ¬(sa 0 = false ∧ sa 1 = true ∧ sa 2 = true) ∧
               ¬(sa 0 = false ∧ sa 1 = true ∧ sa 2 = false) ∧
               ¬(sa 0 = false ∧ sa 1 = false ∧ sa 2 = false))
        (hsb : ¬(sb 0 = false ∧ sb 1 = true ∧ sb 2 = true) ∧
               ¬(sb 0 = false ∧ sb 1 = true ∧ sb 2 = false) ∧
               ¬(sb 0 = false ∧ sb 1 = false ∧ sb 2 = false))
        (hs : r3PosSwapState sa = r3PosSwapState sb)
        (Ca : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sa)
        (Cb : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sb) (hCab : HEq Ca Cb)
        (lb : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sb → Bool),
        (lb ∘ (r3PortResolvedCircleEquiv (r3PosPortMatch hij v sb hsb)).symm)
          (cast (congrArg (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle hs)
            (r3PortResolvedCircleEquiv (r3PosPortMatch hij v sa hsa) Ca)) = lb Cb := by
      intro sa sb hEq hsa hsb hs Ca Cb hCab lb
      subst hEq; cases eq_of_heq hCab; simp
    exact haux hinv (r3PosSwapState_surv (r3PosSwapState_surv hsurv)) hsurv
      (r3PosSwapState_invol (r3PosSwapState sL)) C₁ C₂ hC lL
  right_inv rR := by
    rcases rR with ⟨⟨sR, lR⟩, hsurv⟩
    apply Subtype.ext
    have hinv : r3PosSwapState (r3PosSwapState sR) = sR := r3PosSwapState_invol sR
    refine Sigma.ext hinv ?_
    refine Function.hfunext (congrArg (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle hinv)
      fun C₁ C₂ hC => heq_of_eq ?_
    dsimp only [Function.comp_apply]
    have haux : ∀ {sa sb : Fin (r3WordR i j 1 v).length → Bool} (hEq : sa = sb)
        (Ca : (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle sa)
        (Cb : (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle sb) (hCab : HEq Ca Cb),
        cast (congrArg (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle hEq) Ca = Cb := by
      intro sa sb hEq Ca Cb hCab; subst hEq; cases eq_of_heq hCab; rfl
    rw [Equiv.apply_symm_apply]
    exact congrArg lR (haux hinv C₁ C₂ hC)

/-! ### Boundary points of the disc at the cancelled resolution `(f, t, t)` -/

/-- No boundary point of the disc lies on the small circle of `r3WordL`. -/
private lemma r3PortL_not_mem_bigonSetL {n : ℕ} {i j : Fin (n - 1)} (v : BraidWord n)
    (b : Fin 6) : r3PortL i j 1 v b ∉ r3BigonSetL i j 1 v := by
  intro hmem
  simp only [r3PortL, r3BigonSetL, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hcr := fun {a c : Fin (r3WordL i j 1 v).length} {sl sl' : Fin 4}
      (h : (r3WordL i j 1 v).closure.crossing a sl = (r3WordL i j 1 v).closure.crossing c sl') =>
    Prod.mk.inj ((PDCode.crossingSlotEquiv _).injective
      (by simpa [BraidWord.crossing_closure] using h))
  fin_cases b <;>
    simp only [r3PortCoordL, r3LocalIdx] at hmem <;>
    rcases hmem with h | h | h | h | h | h <;>
    have ⟨h1, h2⟩ := hcr h <;>
    have h1v := congrArg Fin.val h1 <;>
    have h2v := congrArg Fin.val h2 <;>
    simp only [r3_val_zero, r3_val_one, r3_val_two] at h1v <;>
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h2v <;> omega

/-- No boundary point of the disc lies on the small circle of `r3WordR`. -/
private lemma r3PortR_not_mem_bigonSetR {n : ℕ} {i j : Fin (n - 1)} (v : BraidWord n)
    (b : Fin 6) : r3PortR i j 1 v b ∉ r3BigonSetR i j 1 v := by
  intro hmem
  simp only [r3PortR, r3BigonSetR, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hcr := fun {a c : Fin (r3WordR i j 1 v).length} {sl sl' : Fin 4}
      (h : (r3WordR i j 1 v).closure.crossing a sl = (r3WordR i j 1 v).closure.crossing c sl') =>
    Prod.mk.inj ((PDCode.crossingSlotEquiv _).injective
      (by simpa [BraidWord.crossing_closure] using h))
  fin_cases b <;>
    simp only [r3PortCoordR, r3LocalIdx] at hmem <;>
    rcases hmem with h | h | h | h | h | h <;>
    have ⟨h1, h2⟩ := hcr h <;>
    have h1v := congrArg Fin.val h1 <;>
    have h2v := congrArg Fin.val h2 <;>
    simp only [r3_val_zero, r3_val_one, r3_val_two] at h1v <;>
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h2v <;> omega

/-- At the cancelled resolution `(f, t, t)` of `r3WordL`, every arc at the three crossings lies
on a circle through a boundary point of the disc: there is no small circle. -/
private lemma r3State2L_reach_port {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL : Fin (r3WordL i j 1 v).length → Bool}
    (h0 : sL 0 = false) (h1 : sL 1 = true) (h2 : sL 2 = true)
    (a : Fin 3) (sl : Fin 4) :
    ∃ b : Fin 6,
      (⟦(r3WordL i j 1 v).closure.crossing (r3LocalIdx a) sl⟧ :
        (r3WordL i j 1 v).closure.toPDCode.CrossingCircle sL) =
      ⟦r3PortL i j 1 v b⟧ := by
  let wL := r3WordL i j 1 v
  obtain ⟨hsm0', hsm1', hsm2'⟩ := r3Pos_smoothingChoice_eq (r3BigonSpecL hij 1 v) sL
  have hsm0 : wL.closure.toPDCode.smoothingChoice sL 0 = false := by rw [hsm0', h0]
  have hsm1 : wL.closure.toPDCode.smoothingChoice sL 1 = true := by rw [hsm1', h1]
  have hsm2 : wL.closure.toPDCode.smoothingChoice sL 2 = true := by rw [hsm2', h2]
  have he02 : (⟦wL.closure.crossing 0 2⟧ : wL.closure.toPDCode.CrossingCircle sL) =
      ⟦wL.closure.crossing 2 3⟧ :=
    Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (r3WordL_edgePair_0_2 hij 1 v).symm))
  have he12 : (⟦wL.closure.crossing 1 2⟧ : wL.closure.toPDCode.CrossingCircle sL) =
      ⟦wL.closure.crossing 2 0⟧ :=
    Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (r3WordL_edgePair_1_2 hij 1 v).symm))
  have ht0_03 := r3_mk_eq_of_turn wL sL 0 0 3 (by rw [hsm0, PDCode.slotSmoothing_false]; rfl)
  have ht0_12 := r3_mk_eq_of_turn wL sL 0 1 2 (by rw [hsm0, PDCode.slotSmoothing_false]; rfl)
  have ht1_10 := r3_mk_eq_of_turn wL sL 1 1 0 (by rw [hsm1, PDCode.slotSmoothing_true]; rfl)
  have ht1_32 := r3_mk_eq_of_turn wL sL 1 3 2 (by rw [hsm1, PDCode.slotSmoothing_true]; rfl)
  have ht2_01 := r3_mk_eq_of_turn wL sL 2 0 1 (by rw [hsm2, PDCode.slotSmoothing_true]; rfl)
  have ht2_32 := r3_mk_eq_of_turn wL sL 2 3 2 (by rw [hsm2, PDCode.slotSmoothing_true]; rfl)
  fin_cases a <;> fin_cases sl
  · exact ⟨0, ht0_03⟩
  · exact ⟨3, ht0_12.trans (he02.trans ht2_32)⟩
  · exact ⟨3, he02.trans ht2_32⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, ht1_10⟩
  · exact ⟨4, he12.trans ht2_01⟩
  · exact ⟨4, ht1_32.trans (he12.trans ht2_01)⟩
  · exact ⟨4, ht2_01⟩
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨3, ht2_32⟩

/-! ### Edges of the cube of resolutions -/

/-- Two resolutions which differ at two crossings are not joined by an edge. -/
private lemma r3Pos_not_edge_of_two_ne {m : ℕ} {s₁ s₂ : Fin m → Bool} {a b : Fin m}
    (hab : a ≠ b) (ha : s₁ a ≠ s₂ a) (hb : s₁ b ≠ s₂ b) :
    ¬ ∃ c : Fin m, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k := by
  rintro ⟨c, _, _, hst⟩
  by_cases hca : c = a
  · subst hca; exact hb (hst b hab.symm)
  · exact ha (hst a (Ne.symm hca))

/-- Edges go from `true` to `false`: there is no edge from `s₁` to `s₂` if some crossing is
`false` in `s₁` and `true` in `s₂`. -/
private lemma r3Pos_not_edge_of_false_true {m : ℕ} {s₁ s₂ : Fin m → Bool} {a : Fin m}
    (h1 : s₁ a = false) (h2 : s₂ a = true) :
    ¬ ∃ c : Fin m, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k := by
  rintro ⟨c, hc0, _, hst⟩
  by_cases hca : c = a
  · subst hca; rw [h1] at hc0; exact absurd hc0 (by decide)
  · have := hst a (Ne.symm hca); rw [h1, h2] at this; exact absurd this (by decide)

/-- If two arcs at the three crossings, one on each side, reach the same boundary point, then
`r3PortResolvedCircleEquiv` matches their circles. -/
private lemma r3PortResolvedCircleEquiv_local_eq {n : ℕ} {i j : Fin (n - 1)}
    {hij : (j : ℕ) = i + 1} {v : BraidWord n}
    {sL : Fin (r3WordL i j 1 v).length → Bool} {sR : Fin (r3WordR i j 1 v).length → Bool}
    (M : R3PortMatch hij 1 v sL sR) (aL aR : Fin 3) (slL slR : Fin 4)
    (h : M.toPortL (aL, slL) = M.toPortR (aR, slR)) :
    r3PortResolvedCircleEquiv M (.inl ⟦(r3WordL i j 1 v).closure.crossing (r3LocalIdx aL) slL⟧) =
      .inl ⟦(r3WordR i j 1 v).closure.crossing (r3LocalIdx aR) slR⟧ := by
  rw [congrArg Sum.inl (M.hL_reach aL slL), r3PortResolvedCircleEquiv_inl_port, h,
    ← congrArg Sum.inl (M.hR_reach aR slR)]

/-- No crossing precedes the crossing `0`. -/
private lemma r3_filter_lt_zero {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    #{k : Fin (m + 1 + 1 + 1) | s k = false ∧ k < 0} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨_, hlt⟩; rw [Fin.lt_def, r3_val_zero] at hlt; omega

/-- The number of crossings before the crossing `1` at which `s` is `false`. -/
private lemma r3_filter_lt_one {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    #{k : Fin (m + 1 + 1 + 1) | s k = false ∧ k < 1} = if s 0 = false then 1 else 0 := by
  by_cases h0 : s 0 = false
  · rw [ite_eq_left h0]
    have : Finset.univ.filter (fun k : Fin (m + 1 + 1 + 1) => s k = false ∧ k < 1) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.lt_def, r3_val_one]
      constructor
      · rintro ⟨_, hlt⟩; exact Fin.ext (by rw [r3_val_zero]; omega)
      · rintro rfl; exact ⟨h0, by rw [r3_val_zero]; omega⟩
    rw [this, Finset.card_singleton]
  · rw [ite_eq_right h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ ⟨hk, hlt⟩
    rw [Fin.lt_def, r3_val_one] at hlt
    have hk0 : k = 0 := Fin.ext (by rw [r3_val_zero]; omega)
    subst hk0; exact h0 hk

/-- The number of crossings before the crossing `2` at which `s` is `false`. -/
private lemma r3_filter_lt_two {m : ℕ} (s : Fin (m + 1 + 1 + 1) → Bool) :
    #{k : Fin (m + 1 + 1 + 1) | s k = false ∧ k < 2} =
      (if s 0 = false then 1 else 0) + (if s 1 = false then 1 else 0) := by
  have hsum : ∀ (P : Fin (m + 1 + 1 + 1) → Prop) [DecidablePred P],
      (Finset.univ.filter P).card = ∑ k : Fin (m + 1 + 1 + 1), if P k then 1 else 0 :=
    fun P _ => by simp
  rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : (0 : Fin (m + 1 + 1 + 1)) < 2 := Fin.lt_def.mpr (by rw [r3_val_zero, r3_val_two]; omega)
  have h1 : (1 : Fin (m + 1 + 1 + 1)) < 2 := Fin.lt_def.mpr (by rw [r3_val_one, r3_val_two]; omega)
  have h2 : ¬ ((2 : Fin (m + 1 + 1 + 1)) < 2) := lt_irrefl _
  have hsh : ∀ k : Fin m, ¬ (r3Sh k < (2 : Fin (m + 1 + 1 + 1))) := fun k hlt => by
    rw [Fin.lt_def, r3_val_two] at hlt; simp [r3Sh] at hlt
  simp only [← r3_fin_one_eq, ← r3_fin_two_eq, h0, h1, h2, hsh, and_true, and_false,
    ite_false, Finset.sum_const_zero, add_zero]

private lemma r3Pos_ne_01 {m : ℕ} : (0 : Fin (m + 1 + 1 + 1)) ≠ 1 := fun h => by
  have := congrArg Fin.val h; rw [r3_val_zero, r3_val_one] at this; omega

private lemma r3Pos_ne_02 {m : ℕ} : (0 : Fin (m + 1 + 1 + 1)) ≠ 2 := fun h => by
  have := congrArg Fin.val h; rw [r3_val_zero, r3_val_two] at this; omega

private lemma r3Pos_ne_12 {m : ℕ} : (1 : Fin (m + 1 + 1 + 1)) ≠ 2 := fun h => by
  have := congrArg Fin.val h; rw [r3_val_one, r3_val_two] at this; omega

/-- The three crossings are distinct from the crossings of `v`. -/
private lemma r3Pos_local_ne_sh {m : ℕ} (a : Fin 3) (k : Fin m) :
    r3LocalIdx (m := m) a ≠ r3Sh k := fun h => by
  have hv := congrArg Fin.val h
  fin_cases a <;>
    simp only [r3LocalIdx, r3_val_zero, r3_val_one, r3_val_two, r3Sh, Fin.val_succ] at hv <;>
    omega

/-! ### Local resolutions

A resolution of `r3WordL` or `r3WordR` consists of a local resolution, at the crossings `0`, `1`,
`2`, and a resolution of `v`. The lemmas of this section reduce statements about edges of the
cube to the local resolutions. -/

section LocalResolutions

variable {m : ℕ}

/-- Two resolutions that agree at the crossings of `v` and at the local crossings other than `a`
agree away from the local crossing `a`. -/
private lemma r3_eq_off_local {s t : Fin (m + 1 + 1 + 1) → Bool} (a : Fin 3)
    (h0 : a ≠ 0 → s 0 = t 0) (h1 : a ≠ 1 → s 1 = t 1) (h2 : a ≠ 2 → s 2 = t 2)
    (hsh : ∀ k : Fin m, s (r3Sh k) = t (r3Sh k)) : ∀ k, k ≠ r3LocalIdx a → s k = t k := by
  intro k hk
  rcases r3_fin_cases k with ⟨a', rfl⟩ | ⟨k₀, rfl⟩
  · have ha : a ≠ a' := fun h => hk (congrArg r3LocalIdx h.symm)
    match a' with
    | 0 => exact h0 ha
    | 1 => exact h1 ha
    | 2 => exact h2 ha
  · exact hsh k₀

/-- Two resolutions with the same local resolution that agree at the crossings of `v` other than
`c` agree away from the crossing `c` of `v`. -/
private lemma r3_eq_off_sh {s t : Fin (m + 1 + 1 + 1) → Bool} {c : Fin m}
    (h0 : s 0 = t 0) (h1 : s 1 = t 1) (h2 : s 2 = t 2)
    (hst : ∀ k, k ≠ c → s (r3Sh k) = t (r3Sh k)) : ∀ k, k ≠ r3Sh c → s k = t k := by
  intro k hk
  rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨k₀, rfl⟩
  · match a with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  · exact hst k₀ fun h => hk (congrArg r3Sh h)

/-- Between two resolutions with the same local resolution, every edge of the cube is an edge of
the cube of `v`. -/
private lemma r3_not_edge_of_same_local {s t : Fin (m + 1 + 1 + 1) → Bool}
    (h0 : s 0 = t 0) (h1 : s 1 = t 1) (h2 : s 2 = t 2)
    (hv : ¬ ∃ c : Fin m, s (r3Sh c) = true ∧ t (r3Sh c) = false ∧
      ∀ k, k ≠ c → s (r3Sh k) = t (r3Sh k)) :
    ¬ ∃ c, s c = true ∧ t c = false ∧ ∀ k, k ≠ c → s k = t k := by
  rintro ⟨c, hc0, hc1, hst⟩
  rcases r3_fin_cases c with ⟨a, rfl⟩ | ⟨c, rfl⟩
  · have hst : s (r3LocalIdx a) = t (r3LocalIdx a) := by
      match a with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
    exact absurd (hc0.symm.trans (hst.trans hc1)) (by decide)
  · exact hv ⟨c, hc0, hc1, fun k hk => hst (r3Sh k) fun h => hk
      (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ h)))⟩

/-- `r3LocalEdge a b` holds when the local resolution `b` is obtained from `a` by changing exactly
one crossing from `true` to `false`. -/
private def r3LocalEdge : Bool × Bool × Bool → Bool × Bool × Bool → Bool
  | (a0, a1, a2), (b0, b1, b2) =>
    (a0 && !b0 && a1 == b1 && a2 == b2) || (a1 && !b1 && a0 == b0 && a2 == b2) ||
      (a2 && !b2 && a0 == b0 && a1 == b1)

/-- `r3LocalConn a b` holds when the reduced differential can have a component from the local
resolution `a` to the local resolution `b ≠ a`: either `b` is obtained from `a` by an edge, or
`a = (t, t, f)` and `b = (f, f, t)`, the pair joined by the induced component. -/
private def r3LocalConn (a b : Bool × Bool × Bool) : Bool :=
  r3LocalEdge a b || (a == (true, true, false) && b == (false, false, true))

/-- Two resolutions that agree at the crossings of `v` are joined by an edge of the cube only if
their local resolutions are. -/
private lemma r3_not_edge_of_localEdge {s t : Fin (m + 1 + 1 + 1) → Bool}
    (hsh : ∀ k : Fin m, s (r3Sh k) = t (r3Sh k))
    (h : r3LocalEdge (s 0, s 1, s 2) (t 0, t 1, t 2) = false) :
    ¬ ∃ c, s c = true ∧ t c = false ∧ ∀ k, k ≠ c → s k = t k := by
  rintro ⟨c, hc0, hc1, hst⟩
  rcases r3_fin_cases c with ⟨a, rfl⟩ | ⟨k, rfl⟩
  · match a with
    | 0 =>
      simp [r3LocalEdge, show s 0 = true from hc0, show t 0 = false from hc1,
        hst 1 r3Pos_ne_01.symm, hst 2 r3Pos_ne_02.symm] at h
    | 1 =>
      simp [r3LocalEdge, show s 1 = true from hc0, show t 1 = false from hc1,
        hst 0 r3Pos_ne_01, hst 2 r3Pos_ne_12.symm] at h
    | 2 =>
      simp [r3LocalEdge, show s 2 = true from hc0, show t 2 = false from hc1,
        hst 0 r3Pos_ne_02, hst 1 r3Pos_ne_12] at h
  · exact absurd (hc0.symm.trans ((hsh k).trans hc1)) (by decide)

/-- Two resolutions that differ only at one local crossing do not have the local resolutions
`(t, t, f)` and `(f, f, t)`. -/
private lemma r3_not_S4_S6_of_edge {s t : Fin (m + 1 + 1 + 1) → Bool} {a : Fin 3}
    (hoff : ∀ k, k ≠ r3LocalIdx a → s k = t k) :
    ¬((s 0 = true ∧ s 1 = true ∧ s 2 = false) ∧ (t 0 = false ∧ t 1 = false ∧ t 2 = true) ∧
      ∀ k : Fin m, s (r3Sh k) = t (r3Sh k)) := by
  rintro ⟨⟨h0, h1, -⟩, ⟨h0', h1', -⟩, -⟩
  match a with
  | 0 => exact absurd (h1.symm.trans ((hoff 1 r3Pos_ne_01.symm).trans h1')) (by decide)
  | 1 => exact absurd (h0.symm.trans ((hoff 0 r3Pos_ne_01).trans h0')) (by decide)
  | 2 => exact absurd (h0.symm.trans ((hoff 0 r3Pos_ne_02).trans h0')) (by decide)

/-- The local resolution of `r3PosSwapState s`, computed from the local resolution of `s`. -/
private lemma r3PosSwapState_of_local {s : Fin (m + 1 + 1 + 1) → Bool} {a0 a1 a2 : Bool}
    (h0 : s 0 = a0) (h1 : s 1 = a1) (h2 : s 2 = a2) :
    r3PosSwapState s 0 = (r3PosSwapLocal a0 a1 a2).fst ∧
    r3PosSwapState s 1 = (r3PosSwapLocal a0 a1 a2).snd.fst ∧
    r3PosSwapState s 2 = (r3PosSwapLocal a0 a1 a2).snd.snd := by
  subst h0 h1 h2
  exact ⟨r3PosSwapState_0 s, r3PosSwapState_1 s, r3PosSwapState_2 s⟩

/-- The local resolution of `r3PosSwapState s` is the image of that of `s` under
`r3PosSwapLocal`. -/
private lemma r3PosSwapState_local (s : Fin (m + 1 + 1 + 1) → Bool) :
    (r3PosSwapState s 0, r3PosSwapState s 1, r3PosSwapState s 2) =
      r3PosSwapLocal (s 0) (s 1) (s 2) :=
  Prod.ext (r3PosSwapState_0 s) (Prod.ext (r3PosSwapState_1 s) (r3PosSwapState_2 s))

/-- `r3PosSwapState` sends resolutions with the same local resolution to resolutions with the same
local resolution. -/
private lemma r3PosSwapState_local_congr {s t : Fin (m + 1 + 1 + 1) → Bool}
    (h0 : s 0 = t 0) (h1 : s 1 = t 1) (h2 : s 2 = t 2) :
    r3PosSwapState s 0 = r3PosSwapState t 0 ∧ r3PosSwapState s 1 = r3PosSwapState t 1 ∧
      r3PosSwapState s 2 = r3PosSwapState t 2 :=
  ⟨by rw [r3PosSwapState_0, r3PosSwapState_0, h0, h1, h2],
   by rw [r3PosSwapState_1, r3PosSwapState_1, h0, h1, h2],
   by rw [r3PosSwapState_2, r3PosSwapState_2, h0, h1, h2]⟩

/-- `r3PosSwapState` sends resolutions with different local resolutions to resolutions with
different local resolutions, because it is an involution. -/
private lemma r3PosSwapState_local_ne {s t : Fin (m + 1 + 1 + 1) → Bool}
    (hloc : ¬(s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2)) :
    ¬(r3PosSwapState s 0 = r3PosSwapState t 0 ∧ r3PosSwapState s 1 = r3PosSwapState t 1 ∧
      r3PosSwapState s 2 = r3PosSwapState t 2) := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨e0, e1, e2⟩ := r3PosSwapState_local_congr h0 h1 h2
  rw [r3PosSwapState_invol, r3PosSwapState_invol] at e0 e1 e2
  exact hloc ⟨e0, e1, e2⟩

/-- The five local resolutions of a surviving state. -/
private lemma r3PosSurv_cases {s : Fin (m + 1 + 1 + 1) → Bool}
    (h : ¬(s 0 = false ∧ s 1 = true ∧ s 2 = true) ∧ ¬(s 0 = false ∧ s 1 = true ∧ s 2 = false) ∧
      ¬(s 0 = false ∧ s 1 = false ∧ s 2 = false)) :
    (s 0 = true ∧ s 1 = true ∧ s 2 = true) ∨ (s 0 = true ∧ s 1 = false ∧ s 2 = true) ∨
    (s 0 = true ∧ s 1 = true ∧ s 2 = false) ∨ (s 0 = true ∧ s 1 = false ∧ s 2 = false) ∨
    (s 0 = false ∧ s 1 = false ∧ s 2 = true) := by
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> simp_all

/-- The number of local crossings before the local crossing `a` that are resolved as `false`. -/
private def r3FalseBefore (s : Fin (m + 1 + 1 + 1) → Bool) : Fin 3 → ℕ
  | 0 => 0
  | 1 => if s 0 = false then 1 else 0
  | 2 => (if s 0 = false then 1 else 0) + (if s 1 = false then 1 else 0)

/-- The signs of two edges at local crossings agree when the same number of `false` local
crossings precede them. -/
private lemma r3_card_false_lt_eq {s t : Fin (m + 1 + 1 + 1) → Bool} (a b : Fin 3)
    (h : r3FalseBefore s a = r3FalseBefore t b) :
    #{k : Fin (m + 1 + 1 + 1) | s k = false ∧ k < r3LocalIdx a} =
      #{k : Fin (m + 1 + 1 + 1) | t k = false ∧ k < r3LocalIdx b} := by
  have key : ∀ (u : Fin (m + 1 + 1 + 1) → Bool) (c : Fin 3),
      #{k : Fin (m + 1 + 1 + 1) | u k = false ∧ k < r3LocalIdx c} = r3FalseBefore u c := by
    intro u c
    match c with
    | 0 => exact r3_filter_lt_zero u
    | 1 => exact r3_filter_lt_one u
    | 2 => exact r3_filter_lt_two u
  rw [key, key, h]

/-- Comparison of two sums of polynomials whose second summands vanish. -/
private lemma r3_add_eq_add {K : Type} [CommRing K] {a b c d : K[X]} (h : a = c)
    (hb : b = 0) (hd : d = 0) : a + b = c + d := by
  rw [h, hb, hd]

end LocalResolutions

/-! ### Vanishing of components of the reduced differential -/

section Vanishing

variable {K : Type} [CommRing K] {n : ℕ} {x y z : Fin (n - 1) × ℤˣ} {v : BraidWord n}

/-- For a resolution `s` over `(t, t, f)`, the resolution `r3State2 true s` has local resolution
`(f, t, t)` and agrees with `s` at the crossings of `v`. -/
private lemma r3State2_local (_spec : R3BigonSpec (x :: y :: z :: v) true)
    (s : Fin (x :: y :: z :: v).length → Bool) (h1 : s 1 = true) :
    r3State2 true s 0 = false ∧ r3State2 true s 1 = true ∧ r3State2 true s 2 = true ∧
      ∀ k : Fin v.length, r3State2 true s (r3Sh k) = s (r3Sh k) := by
  refine ⟨?_, ?_, ?_, fun k => ?_⟩ <;> dsimp only [r3State2]
  · rw [Function.update_of_ne r3Pos_ne_02, Function.update_self]; rfl
  · rw [Function.update_of_ne r3Pos_ne_12, Function.update_of_ne r3Pos_ne_01.symm, h1]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (show r3Sh k ≠ 2 from (r3Pos_local_ne_sh 2 k).symm),
      Function.update_of_ne (show r3Sh k ≠ 0 from (r3Pos_local_ne_sh 0 k).symm)]

/-- The induced component of `r3PosDiff` into a surviving state vanishes unless the source lies
over `(t, t, f)`, the target over `(f, f, t)`, and the two agree at the crossings of `v`: the
only edge from `(f, t, t)` to a surviving local resolution is the one to `(f, f, t)`. -/
private lemma r3Pos_schur_eq_zero (spec : R3BigonSpec (x :: y :: z :: v) true)
    {s₁ s₂ : Fin (x :: y :: z :: v).length → Bool}
    (l₁ : (BraidWord.closure (x :: y :: z :: v)).toPDCode.ResolvedCircle s₁ → Bool)
    (l₂ : (BraidWord.closure (x :: y :: z :: v)).toPDCode.ResolvedCircle s₂ → Bool)
    (hsurv : r3PosSurv (x :: y :: z :: v) ⟨s₂, l₂⟩)
    (h : ¬((s₁ 0 = true ∧ s₁ 1 = true ∧ s₁ 2 = false) ∧
      (s₂ 0 = false ∧ s₂ 1 = false ∧ s₂ 2 = true) ∧
      ∀ k : Fin v.length, s₁ (r3Sh k) = s₂ (r3Sh k))) :
    (if h4 : s₁ 0 = true ∧ s₁ 1 = true ∧ s₁ 2 = false then
      (braidAnnularDeformedComplex (x :: y :: z :: v) K).d ⟨s₂, l₂⟩
        (r3Transport42 spec ⟨s₁, l₁⟩ h4)
      else 0) = 0 := by
  split_ifs with h4
  swap
  · rfl
  obtain ⟨h0, h1, h2, hsh⟩ := r3State2_local spec s₁ h4.right.left
  refine braidAnnularDeformedComplex_d_eq_zero_of_not_edge _ ?_
  -- Unfold `r3Transport42`: its resolution is `r3State2 true s₁`.
  change ¬ ∃ c, r3State2 true s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → r3State2 true s₁ k = s₂ k
  rintro ⟨c, hc0, hc1, hst⟩
  rcases r3_fin_cases c with ⟨a, rfl⟩ | ⟨k, rfl⟩
  · match a with
    | 0 => exact absurd (h0.symm.trans hc0) (by decide)
    | 1 =>
      exact h ⟨h4, ⟨(hst 0 r3Pos_ne_01).symm.trans h0, hc1,
        (hst 2 r3Pos_ne_12.symm).symm.trans h2⟩,
        fun k => (hsh k).symm.trans (hst _ (r3Pos_local_ne_sh 1 k).symm)⟩
    | 2 =>
      exact hsurv.right.left ⟨(hst 0 r3Pos_ne_02).symm.trans h0,
        (hst 1 r3Pos_ne_12).symm.trans h1, hc1⟩
  · exact hsurv.left ⟨(hst 0 (r3Pos_local_ne_sh 0 k)).symm.trans h0,
      (hst 1 (r3Pos_local_ne_sh 1 k)).symm.trans h1,
      (hst 2 (r3Pos_local_ne_sh 2 k)).symm.trans h2⟩

/-- The component of `r3PosDiff` between two surviving states with different local resolutions
vanishes, unless the two states agree at the crossings of `v` and their local resolutions satisfy
`r3LocalConn`. -/
private lemma r3PosDiff_eq_zero (spec : R3BigonSpec (x :: y :: z :: v) true)
    (r₁ r₂ : r3PosR2 (x :: y :: z :: v))
    (hloc : ¬(r₁.val.fst 0 = r₂.val.fst 0 ∧ r₁.val.fst 1 = r₂.val.fst 1 ∧
      r₁.val.fst 2 = r₂.val.fst 2))
    (h : (∀ k : Fin v.length, r₁.val.fst (r3Sh k) = r₂.val.fst (r3Sh k)) →
      r3LocalConn (r₁.val.fst 0, r₁.val.fst 1, r₁.val.fst 2)
        (r₂.val.fst 0, r₂.val.fst 1, r₂.val.fst 2) = false) :
    r3PosDiff K spec r₂ r₁ = 0 := by
  rcases r₁ with ⟨⟨s₁, l₁⟩, hsurv1⟩
  rcases r₂ with ⟨⟨s₂, l₂⟩, hsurv2⟩
  dsimp only at hloc h
  -- There is no edge from `s₁` to `s₂`.
  have hedge : ¬ ∃ c, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k := by
    by_cases hsh : ∀ k : Fin v.length, s₁ (r3Sh k) = s₂ (r3Sh k)
    · refine r3_not_edge_of_localEdge hsh ?_
      have hconn := h hsh
      rw [r3LocalConn, Bool.or_eq_false_iff] at hconn
      exact hconn.left
    · push Not at hsh
      obtain ⟨k, hk⟩ := hsh
      obtain ⟨a, ha⟩ : ∃ a : Fin 3, s₁ (r3LocalIdx a) ≠ s₂ (r3LocalIdx a) := by
        by_contra hall; push Not at hall; exact hloc ⟨hall 0, hall 1, hall 2⟩
      exact r3Pos_not_edge_of_two_ne (r3Pos_local_ne_sh a k) ha hk
  have hd : (braidAnnularDeformedComplex (x :: y :: z :: v) K).d ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = 0 :=
    braidAnnularDeformedComplex_d_eq_zero_of_not_edge _ hedge
  -- The induced component vanishes as well.
  have hschur := r3Pos_schur_eq_zero (K := K) spec l₁ l₂ hsurv2 (by
    rintro ⟨h4, h6, hsh⟩
    have hconn := h hsh
    rw [h4.left, h4.right.left, h4.right.right, h6.left, h6.right.left, h6.right.right] at hconn
    exact absurd hconn (by decide))
  -- Unfold `r3PosDiff`: the entry is the sum of the direct and the induced component.
  change (braidAnnularDeformedComplex (x :: y :: z :: v) K).d ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ + _ = 0
  rw [hd, zero_add]
  exact hschur

end Vanishing

/-! ### Comparing entries of the two differentials -/

/-- A bijection between the circles of a resolution of `r3WordL` and the circles of a resolution
of `r3WordR` is compatible with the boundary of the three-crossing tangle if it matches the six
boundary ports, the half-edges at the crossings of `v` and the crossingless components, and
preserves essentiality. -/
private abbrev R3PortCompat {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (v : BraidWord n)
    {sL : Fin (r3WordL i j 1 v).length → Bool} {sR : Fin (r3WordR i j 1 v).length → Bool}
    (e : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sL ≃
      (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle sR) : Prop :=
  (∀ b : Fin 6, e (.inl ⟦r3PortL i j 1 v b⟧) = .inl ⟦r3PortR i j 1 v b⟧) ∧
  (∀ (k : Fin v.length) (sl : Fin 4),
    e (.inl ⟦(r3WordL i j 1 v).closure.crossing (r3Sh k) sl⟧) =
      .inl ⟦(r3WordR i j 1 v).closure.crossing (r3Sh k) sl⟧) ∧
  (∀ c, e (.inr c) = .inr (r3CrossinglessEquiv hij 1 v c)) ∧
  ∀ C, (braidAnnularCut (r3WordR i j 1 v)).circleEssential sR (e C) =
    (braidAnnularCut (r3WordL i j 1 v)).circleEssential sL C

/-- The bijection of circles attached to a port matching is compatible with the boundary. -/
private lemma r3PortResolvedCircleEquiv_portCompat {n : ℕ} {i j : Fin (n - 1)}
    {hij : (j : ℕ) = i + 1} {v : BraidWord n}
    {sL : Fin (r3WordL i j 1 v).length → Bool} {sR : Fin (r3WordR i j 1 v).length → Bool}
    (M : R3PortMatch hij 1 v sL sR) : R3PortCompat hij v (r3PortResolvedCircleEquiv M) :=
  ⟨r3PortResolvedCircleEquiv_inl_port M, r3PortResolvedCircleEquiv_inl_sh M,
    r3PortResolvedCircleEquiv_inr M, r3PortResolvedCircleEquiv_circleEssential M⟩

/-- Two bijections of circles compatible with the boundary commute with the saddle maps, provided
every local half-edge of the source resolution lies on a circle through a boundary port. -/
private lemma r3Pos_saddle_of_port_sh {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n)
    {sLa sLb : Fin (r3WordL i j 1 v).length → Bool}
    {sRa sRb : Fin (r3WordR i j 1 v).length → Bool}
    {cL : Fin (r3WordL i j 1 v).length} {cR : Fin (r3WordR i j 1 v).length}
    (hstL : ∀ k, k ≠ cL → sLa k = sLb k) (hstR : ∀ k, k ≠ cR → sRa k = sRb k)
    (h1 : #((r3WordL i j 1 v).closure.toPDCode.circlesAt sLb cL) = 1)
    (h2 : #((r3WordR i j 1 v).closure.toPDCode.circlesAt sRb cR) = 1)
    (ea : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sLa ≃
      (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle sRa)
    (eb : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sLb ≃
      (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle sRb)
    (hea : R3PortCompat hij v ea) (heb : R3PortCompat hij v eb)
    (hreach : ∀ (a : Fin 3) (sl : Fin 4), ∃ b : Fin 6,
      (⟦(r3WordL i j 1 v).closure.crossing (r3LocalIdx a) sl⟧ :
        (r3WordL i j 1 v).closure.toPDCode.CrossingCircle sLa) = ⟦r3PortL i j 1 v b⟧)
    (C : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sLa) :
    eb ((r3WordL i j 1 v).closure.toPDCode.saddleResolvedCircleMap hstL h1 C) =
      (r3WordR i j 1 v).closure.toPDCode.saddleResolvedCircleMap hstR h2 (ea C) := by
  let wL := r3WordL i j 1 v
  obtain ⟨hea_port, hea_sh, hea_inr, -⟩ := hea
  obtain ⟨heb_port, heb_sh, heb_inr, -⟩ := heb
  cases C with
  | inr c =>
    rw [PDCode.saddleResolvedCircleMap_inr, hea_inr, PDCode.saddleResolvedCircleMap_inr, heb_inr]
  | inl q =>
    induction q using Quotient.ind with
    | _ h =>
      obtain ⟨⟨k, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv wL.length).surjective h
      rw [← BraidWord.crossing_closure wL k sl]
      rcases r3_fin_cases k with ⟨a, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨b, hb⟩ := hreach a sl
        rw [congrArg Sum.inl hb, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk,
          hea_port b, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk, heb_port b]
      · rw [PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk, hea_sh m sl,
          PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk, heb_sh m sl]

/-- Comparison of an entry of the differential for `r3WordL` with an entry for `r3WordR`. Let
`sLa → sLb` be an edge at the crossing `cL` and `sRa → sRb` an edge at the crossing `cR`, and let
`es`, `et` be bijections between the circles of the sources and of the targets that are
compatible with the boundary and match the two arcs at `cL` with the two arcs at `cR`. If the two
edges have the same sign, the entries between corresponding enhanced states agree. -/
private lemma r3Pos_d_eq_of_portCompat {K : Type} [CommRing K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1) (v : BraidWord n)
    {sLa sLb : Fin (r3WordL i j 1 v).length → Bool}
    {sRa sRb : Fin (r3WordR i j 1 v).length → Bool}
    {cL : Fin (r3WordL i j 1 v).length} {cR : Fin (r3WordR i j 1 v).length}
    {es : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sLa ≃
      (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle sRa}
    {et : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sLb ≃
      (r3WordR i j 1 v).closure.toPDCode.ResolvedCircle sRb}
    (hes : R3PortCompat hij v es) (het : R3PortCompat hij v et)
    (hreach_s : ∀ (a : Fin 3) (sl : Fin 4), ∃ b : Fin 6,
      (⟦(r3WordL i j 1 v).closure.crossing (r3LocalIdx a) sl⟧ :
        (r3WordL i j 1 v).closure.toPDCode.CrossingCircle sLa) = ⟦r3PortL i j 1 v b⟧)
    (hreach_t : ∀ (a : Fin 3) (sl : Fin 4), ∃ b : Fin 6,
      (⟦(r3WordL i j 1 v).closure.crossing (r3LocalIdx a) sl⟧ :
        (r3WordL i j 1 v).closure.toPDCode.CrossingCircle sLb) = ⟦r3PortL i j 1 v b⟧)
    (hcL0 : sLa cL = true) (hcL1 : sLb cL = false) (hstL : ∀ k, k ≠ cL → sLa k = sLb k)
    (hcR0 : sRa cR = true) (hcR1 : sRb cR = false) (hstR : ∀ k, k ≠ cR → sRa k = sRb k)
    (hs_match : es (.inl ⟦(r3WordL i j 1 v).closure.crossing cL 0⟧) =
        .inl ⟦(r3WordR i j 1 v).closure.crossing cR 0⟧ ∧
      es (.inl ⟦(r3WordL i j 1 v).closure.crossing cL 2⟧) =
        .inl ⟦(r3WordR i j 1 v).closure.crossing cR 2⟧)
    (ht_match : et (.inl ⟦(r3WordL i j 1 v).closure.crossing cL 0⟧) =
        .inl ⟦(r3WordR i j 1 v).closure.crossing cR 0⟧ ∧
      et (.inl ⟦(r3WordL i j 1 v).closure.crossing cL 2⟧) =
        .inl ⟦(r3WordR i j 1 v).closure.crossing cR 2⟧)
    (hcnt : #{k : Fin (r3WordR i j 1 v).length | sRa k = false ∧ k < cR} =
      #{k : Fin (r3WordL i j 1 v).length | sLa k = false ∧ k < cL})
    (l₁ : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sLa → Bool)
    (l₂ : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sLb → Bool) :
    (braidAnnularDeformedComplex (r3WordR i j 1 v) K).d ⟨sRb, l₂ ∘ et.symm⟩ ⟨sRa, l₁ ∘ es.symm⟩ =
      (braidAnnularDeformedComplex (r3WordL i j 1 v) K).d ⟨sLb, l₂⟩ ⟨sLa, l₁⟩ := by
  have h := annularDeformedComplex_d_eq_of_circleEquiv (K := K)
    (r3WordL i j 1 v).closure (r3WordL i j 1 v).isPlanar_closure (braidAnnularCut (r3WordL i j 1 v))
    (r3WordR i j 1 v).closure (r3WordR i j 1 v).isPlanar_closure (braidAnnularCut (r3WordR i j 1 v))
    hcL0 hcL1 hstL hcR0 hcR1 hstR es et hes.right.right.right het.right.right.right
    (Or.inl hs_match) (Or.inl ht_match)
    (fun h1 h2 => r3Pos_saddle_of_port_sh hij v hstL hstR h1 h2 es et hes het hreach_s)
    (fun h1 h2 => r3Pos_saddle_of_port_sh hij v (fun k hk => (hstL k hk).symm)
      (fun k hk => (hstR k hk).symm) h1 h2 et es het hes hreach_t)
    1 (by rw [hcnt, one_mul]) l₁ l₂
  -- Unfold `braidAnnularDeformedComplex`.
  change (annularDeformedComplex (r3WordR i j 1 v).closure _ K _).d _ _ =
    (annularDeformedComplex (r3WordL i j 1 v).closure _ K _).d _ _
  simpa only [Int.cast_one, one_mul] using h

/-- For a resolution `sL₁` over `(t, t, f)` on the left, the transport to `(f, t, t)` followed by
the port bijection is compatible with the boundary: the transport only moves the small circle. -/
private lemma r3Pos_S4_es_props {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL₁ : Fin (r3WordL i j 1 v).length → Bool}
    (h10 : sL₁ 0 = true) (h11 : sL₁ 1 = true) (h12 : sL₁ 2 = false)
    {sR₁ : Fin (r3WordR i j 1 v).length → Bool} (M4 : R3PortMatch hij 1 v sL₁ sR₁) :
    R3PortCompat hij v ((r3Transport42Equiv (r3BigonSpecL hij 1 v) h10 h11 h12).symm.trans
      (r3PortResolvedCircleEquiv M4)) := by
  let specL := r3BigonSpecL hij 1 v
  let tr := r3Transport42Equiv specL h10 h11 h12
  refine ⟨fun b => ?_, fun k sl => ?_, fun c => ?_, fun C => ?_⟩
  · have htr : tr.symm (.inl ⟦r3PortL i j 1 v b⟧) = .inl ⟦r3PortL i j 1 v b⟧ := by
      rw [Equiv.symm_apply_eq]
      exact (r3Transport42Equiv_inl_of_not_mem specL h10 h11 h12
        (by rw [r3BigonSpecL_bigonSet]; exact r3PortL_not_mem_bigonSetL v b)).symm
    exact (congrArg (r3PortResolvedCircleEquiv M4) htr).trans
      (r3PortResolvedCircleEquiv_inl_port M4 b)
  · have htr : tr.symm (.inl ⟦(r3WordL i j 1 v).closure.crossing (r3Sh k) sl⟧) =
        .inl ⟦(r3WordL i j 1 v).closure.crossing (r3Sh k) sl⟧ := by
      rw [Equiv.symm_apply_eq]
      exact (r3Transport42Equiv_inl_of_not_mem specL h10 h11 h12
        (specL.hdisj (r3Sh k) sl (by simp [r3Sh]))).symm
    exact (congrArg (r3PortResolvedCircleEquiv M4) htr).trans
      (r3PortResolvedCircleEquiv_inl_sh M4 k sl)
  · dsimp only [Equiv.trans_apply]
    have : tr.symm (.inr c) = .inr c := by
      rw [Equiv.symm_apply_eq]; exact (r3Transport42Equiv_inr specL h10 h11 h12 c).symm
    rw [this, r3PortResolvedCircleEquiv_inr]
  · dsimp only [Equiv.trans_apply]; rw [r3PortResolvedCircleEquiv_circleEssential M4]
    have htr := r3Transport42Equiv_circleEssential specL h10 h11 h12 (tr.symm C)
    rw [Equiv.apply_symm_apply] at htr; exact htr.symm

/-- For a resolution `sR₁` over `(t, t, f)` on the right, the port bijection followed by the
transport to `(f, t, t)` is compatible with the boundary. -/
private lemma r3Pos_S3_es_props {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (v : BraidWord n) {sL₁ : Fin (r3WordL i j 1 v).length → Bool}
    {sR₁ : Fin (r3WordR i j 1 v).length → Bool}
    (hsR1_0 : sR₁ 0 = true) (hsR1_1 : sR₁ 1 = true) (hsR1_2 : sR₁ 2 = false)
    (M3 : R3PortMatch hij 1 v sL₁ sR₁) :
    R3PortCompat hij v ((r3PortResolvedCircleEquiv M3).trans
      (r3Transport42Equiv (r3BigonSpecR hij 1 v) hsR1_0 hsR1_1 hsR1_2)) := by
  let specR := r3BigonSpecR hij 1 v
  let tr := r3Transport42Equiv specR hsR1_0 hsR1_1 hsR1_2
  refine ⟨fun b => ?_, fun k sl => ?_, fun c => ?_, fun C => ?_⟩
  · have hnm : r3PortR i j 1 v b ∉ specR.bigonSet := by
      change r3PortR i j 1 v b ∉ (r3BigonSpecR hij 1 v).bigonSet -- unfold `specR`
      rw [r3BigonSpecR_bigonSet]; exact r3PortR_not_mem_bigonSetR v b
    exact (congrArg tr (r3PortResolvedCircleEquiv_inl_port M3 b)).trans
      (r3Transport42Equiv_inl_of_not_mem specR hsR1_0 hsR1_1 hsR1_2 hnm)
  · exact (congrArg tr (r3PortResolvedCircleEquiv_inl_sh M3 k sl)).trans
      (r3Transport42Equiv_inl_of_not_mem specR hsR1_0 hsR1_1 hsR1_2
        (specR.hdisj (r3Sh k) sl (by simp [r3Sh])))
  · dsimp only [Equiv.trans_apply]
    rw [r3PortResolvedCircleEquiv_inr, r3Transport42Equiv_inr]
  · dsimp only [Equiv.trans_apply]
    rw [r3Transport42Equiv_circleEssential, r3PortResolvedCircleEquiv_circleEssential]

/-! ### The two reduced differentials agree

Name the surviving local resolutions of `r3WordL` as follows; `r3PosSwapState` exchanges `S3`
with `S4` and `S5` with `S6`, and the same names are used on the right after this exchange.

| name | left        | right       |
|------|-------------|-------------|
| `S1` | `(t, t, t)` | `(t, t, t)` |
| `S3` | `(t, f, t)` | `(t, t, f)` |
| `S4` | `(t, t, f)` | `(t, f, t)` |
| `S5` | `(t, f, f)` | `(f, f, t)` |
| `S6` | `(f, f, t)` | `(t, f, f)` |

Between states with different local resolutions the reduced differential has six kinds of
components: `S1 → S3`, `S1 → S4`, `S3 → S6` and `S4 → S5` are edges of the cube on both sides;
`S4 → S6` is the induced component on the left and an edge on the right; `S3 → S5` is an edge on
the left and the induced component on the right. -/

/-- The entry of the reduced differential of `r3WordL` at a pair of surviving states agrees with
the entry of the reduced differential of `r3WordR` at the corresponding pair of states. -/
private abbrev R3PosDiffEq (K : Type) [CommRing K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : (j : ℕ) = i + 1) (v : BraidWord n)
    {sL₁ sL₂ : Fin (r3WordL i j 1 v).length → Bool}
    {l₁ : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sL₁ → Bool}
    {l₂ : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sL₂ → Bool}
    (hsurv1 : r3PosSurv (r3WordL i j 1 v) ⟨sL₁, l₁⟩)
    (hsurv2 : r3PosSurv (r3WordL i j 1 v) ⟨sL₂, l₂⟩) : Prop :=
  r3PosDiff K (r3BigonSpecR hij 1 v) (r3PosBasisEquiv hij v ⟨⟨sL₂, l₂⟩, hsurv2⟩)
      (r3PosBasisEquiv hij v ⟨⟨sL₁, l₁⟩, hsurv1⟩) =
    r3PosDiff K (r3BigonSpecL hij 1 v) ⟨⟨sL₂, l₂⟩, hsurv2⟩ ⟨⟨sL₁, l₁⟩, hsurv1⟩

section R3PosDiffHelpers

variable {K : Type} [CommRing K] {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
  (v : BraidWord n) {sL₁ sL₂ : Fin (r3WordL i j 1 v).length → Bool}
  {l₁ : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sL₁ → Bool}
  {l₂ : (r3WordL i j 1 v).closure.toPDCode.ResolvedCircle sL₂ → Bool}
  (hsurv1 : r3PosSurv (r3WordL i j 1 v) ⟨sL₁, l₁⟩)
  (hsurv2 : r3PosSurv (r3WordL i j 1 v) ⟨sL₂, l₂⟩)

/-- Both entries vanish for two states with different local resolutions, unless the states agree
at the crossings of `v` and their local resolutions satisfy `r3LocalConn`, on the left or on the
right. -/
private lemma r3PosDiff_eq_of_not_conn
    (hloc : ¬(sL₁ 0 = sL₂ 0 ∧ sL₁ 1 = sL₂ 1 ∧ sL₁ 2 = sL₂ 2))
    (h : (∀ k : Fin v.length, sL₁ (r3Sh k) = sL₂ (r3Sh k)) →
      r3LocalConn (sL₁ 0, sL₁ 1, sL₁ 2) (sL₂ 0, sL₂ 1, sL₂ 2) = false ∧
      r3LocalConn (r3PosSwapLocal (sL₁ 0) (sL₁ 1) (sL₁ 2))
        (r3PosSwapLocal (sL₂ 0) (sL₂ 1) (sL₂ 2)) = false) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  have hL := r3PosDiff_eq_zero (K := K) (r3BigonSpecL hij 1 v) ⟨⟨sL₁, l₁⟩, hsurv1⟩
    ⟨⟨sL₂, l₂⟩, hsurv2⟩ hloc (fun hsh => (h hsh).left)
  have hR := r3PosDiff_eq_zero (K := K) (r3BigonSpecR hij 1 v)
    (r3PosBasisEquiv hij v ⟨⟨sL₁, l₁⟩, hsurv1⟩) (r3PosBasisEquiv hij v ⟨⟨sL₂, l₂⟩, hsurv2⟩)
    (r3PosSwapState_local_ne hloc) (fun hsh => by
      -- The local resolutions on the right are the images under `r3PosSwapLocal`.
      change r3LocalConn (r3PosSwapState sL₁ 0, r3PosSwapState sL₁ 1, r3PosSwapState sL₁ 2)
        (r3PosSwapState sL₂ 0, r3PosSwapState sL₂ 1, r3PosSwapState sL₂ 2) = false
      rw [r3PosSwapState_local, r3PosSwapState_local]
      exact (h hsh).right)
  exact hR.trans hL.symm

/-- A component that is an edge of the cube on both sides: at the local crossing `aL` on the
left and at the local crossing `aR` on the right. The entries agree when the port matchings of
the source and of the target match the two arcs at `aL` with the two arcs at `aR`, and the two
edges have the same sign. -/
private lemma r3PosDiff_eq_of_direct (aL aR : Fin 3)
    (hL0 : sL₁ (r3LocalIdx aL) = true) (hL1 : sL₂ (r3LocalIdx aL) = false)
    (hLoff : ∀ k, k ≠ r3LocalIdx aL → sL₁ k = sL₂ k)
    (hR0 : r3PosSwapState sL₁ (r3LocalIdx aR) = true)
    (hR1 : r3PosSwapState sL₂ (r3LocalIdx aR) = false)
    (hRoff : ∀ k, k ≠ r3LocalIdx aR → r3PosSwapState sL₁ k = r3PosSwapState sL₂ k)
    (hM₁ : (r3PosPortMatch hij v sL₁ hsurv1).toPortL (aL, 0) =
        (r3PosPortMatch hij v sL₁ hsurv1).toPortR (aR, 0) ∧
      (r3PosPortMatch hij v sL₁ hsurv1).toPortL (aL, 2) =
        (r3PosPortMatch hij v sL₁ hsurv1).toPortR (aR, 2))
    (hM₂ : (r3PosPortMatch hij v sL₂ hsurv2).toPortL (aL, 0) =
        (r3PosPortMatch hij v sL₂ hsurv2).toPortR (aR, 0) ∧
      (r3PosPortMatch hij v sL₂ hsurv2).toPortL (aL, 2) =
        (r3PosPortMatch hij v sL₂ hsurv2).toPortR (aR, 2))
    (hcnt : r3FalseBefore (r3PosSwapState sL₁) aR = r3FalseBefore sL₁ aL) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  let M₁ := r3PosPortMatch hij v sL₁ hsurv1; let M₂ := r3PosPortMatch hij v sL₂ hsurv2
  -- The direct components agree.
  have hd := r3Pos_d_eq_of_portCompat (K := K) hij v
    (r3PortResolvedCircleEquiv_portCompat M₁) (r3PortResolvedCircleEquiv_portCompat M₂)
    (fun a sl => ⟨_, M₁.hL_reach a sl⟩) (fun a sl => ⟨_, M₂.hL_reach a sl⟩)
    hL0 hL1 hLoff hR0 hR1 hRoff
    ⟨r3PortResolvedCircleEquiv_local_eq M₁ aL aR 0 0 hM₁.left,
      r3PortResolvedCircleEquiv_local_eq M₁ aL aR 2 2 hM₁.right⟩
    ⟨r3PortResolvedCircleEquiv_local_eq M₂ aL aR 0 0 hM₂.left,
      r3PortResolvedCircleEquiv_local_eq M₂ aL aR 2 2 hM₂.right⟩
    (r3_card_false_lt_eq aR aL hcnt) l₁ l₂
  -- The induced components vanish on both sides.
  have hSL := r3Pos_schur_eq_zero (K := K) (r3BigonSpecL hij 1 v) l₁ l₂ hsurv2
    (r3_not_S4_S6_of_edge hLoff)
  have hSR := r3Pos_schur_eq_zero (K := K) (r3BigonSpecR hij 1 v)
    (l₁ ∘ (r3PortResolvedCircleEquiv M₁).symm) (l₂ ∘ (r3PortResolvedCircleEquiv M₂).symm)
    (r3PosSwapState_surv hsurv2) (r3_not_S4_S6_of_edge hRoff)
  -- Unfold `r3PosDiff`: each entry is the sum of a direct and an induced component.
  dsimp only [R3PosDiffEq, r3PosDiff, Matrix.of_apply, r3PosBasisEquiv, Equiv.coe_fn_mk]
  exact r3_add_eq_add hd hSR hSL

/-- Two states with the same local resolution: the components are edges of the cube of `v`, on
both sides, and the port bijections fix the circles through the crossings of `v`. -/
private lemma r3PosDiff_eq_same_local (heq0 : sL₁ 0 = sL₂ 0) (heq1 : sL₁ 1 = sL₂ 1)
    (heq2 : sL₁ 2 = sL₂ 2) : R3PosDiffEq K hij v hsurv1 hsurv2 := by
  let M₁ := r3PosPortMatch hij v sL₁ hsurv1; let M₂ := r3PosPortMatch hij v sL₂ hsurv2
  obtain ⟨hR0, hR1, hR2⟩ := r3PosSwapState_local_congr heq0 heq1 heq2
  -- The induced components vanish: their source and target have different local resolutions.
  have hSL := r3Pos_schur_eq_zero (K := K) (r3BigonSpecL hij 1 v) l₁ l₂ hsurv2 (by
    rintro ⟨⟨h, -, -⟩, ⟨h', -, -⟩, -⟩
    exact absurd ((h.symm.trans heq0).trans h') (by decide))
  have hSR := r3Pos_schur_eq_zero (K := K) (r3BigonSpecR hij 1 v)
    (l₁ ∘ (r3PortResolvedCircleEquiv M₁).symm) (l₂ ∘ (r3PortResolvedCircleEquiv M₂).symm)
    (r3PosSwapState_surv hsurv2) (by
      rintro ⟨⟨h, -, -⟩, ⟨h', -, -⟩, -⟩
      exact absurd ((h.symm.trans hR0).trans h') (by decide))
  -- Unfold `r3PosDiff`: each entry is the sum of a direct and an induced component.
  dsimp only [R3PosDiffEq, r3PosDiff, Matrix.of_apply, r3PosBasisEquiv, Equiv.coe_fn_mk]
  refine r3_add_eq_add ?_ hSR hSL
  by_cases hedge : ∃ c : Fin v.length,
      sL₁ (r3Sh c) = true ∧ sL₂ (r3Sh c) = false ∧ ∀ k, k ≠ c → sL₁ (r3Sh k) = sL₂ (r3Sh k)
  · -- An edge at the crossing `c` of `v`.
    obtain ⟨c, hc0, hc1, hst⟩ := hedge
    exact r3Pos_d_eq_of_portCompat hij v
      (r3PortResolvedCircleEquiv_portCompat M₁) (r3PortResolvedCircleEquiv_portCompat M₂)
      (fun a sl => ⟨_, M₁.hL_reach a sl⟩) (fun a sl => ⟨_, M₂.hL_reach a sl⟩)
      (cL := r3Sh c) (cR := r3Sh c) hc0 hc1 (r3_eq_off_sh heq0 heq1 heq2 hst)
      hc0 hc1 (r3_eq_off_sh (s := r3PosSwapState sL₁) (t := r3PosSwapState sL₂) hR0 hR1 hR2 hst)
      ⟨r3PortResolvedCircleEquiv_inl_sh M₁ c 0, r3PortResolvedCircleEquiv_inl_sh M₁ c 2⟩
      ⟨r3PortResolvedCircleEquiv_inl_sh M₂ c 0, r3PortResolvedCircleEquiv_inl_sh M₂ c 2⟩
      (r3PosSwapState_false_lt_sh sL₁ c) l₁ l₂
  · -- No edge on either side.
    exact (braidAnnularDeformedComplex_d_eq_zero_of_not_edge (r3WordR i j 1 v)
      (x₁ := ⟨_, _⟩) (x₂ := ⟨_, _⟩)
      (r3_not_edge_of_same_local (s := r3PosSwapState sL₁) (t := r3PosSwapState sL₂)
        hR0 hR1 hR2 hedge)).trans
      (braidAnnularDeformedComplex_d_eq_zero_of_not_edge (r3WordL i j 1 v)
        (x₁ := ⟨_, _⟩) (x₂ := ⟨_, _⟩) (r3_not_edge_of_same_local heq0 heq1 heq2 hedge)).symm

variable (hsh : ∀ k : Fin v.length, sL₁ (r3Sh k) = sL₂ (r3Sh k))
include hsh

/-- `S1 → S3`: the edge at the crossing `1` on the left and at the crossing `2` on the right. -/
private lemma r3PosDiff_eq_S1_S3 (h10 : sL₁ 0 = true) (h11 : sL₁ 1 = true) (h12 : sL₁ 2 = true)
    (h20 : sL₂ 0 = true) (h21 : sL₂ 1 = false) (h22 : sL₂ 2 = true) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  obtain ⟨hR10, hR11, hR12⟩ : r3PosSwapState sL₁ 0 = true ∧ r3PosSwapState sL₁ 1 = true ∧
    r3PosSwapState sL₁ 2 = true := r3PosSwapState_of_local h10 h11 h12
  obtain ⟨hR20, hR21, hR22⟩ : r3PosSwapState sL₂ 0 = true ∧ r3PosSwapState sL₂ 1 = true ∧
    r3PosSwapState sL₂ 2 = false := r3PosSwapState_of_local h20 h21 h22
  obtain ⟨hM1, hM1', -, -⟩ := r3PosPortMatch_toPort_S1 hij v hsurv1 h10 h11 h12
  obtain ⟨hM2, hM2', -, -, -, -⟩ := r3PosPortMatch_toPort_S3 hij v hsurv2 h20 h21 h22
  exact r3PosDiff_eq_of_direct hij v hsurv1 hsurv2 1 2 h11 h21
    (r3_eq_off_local 1 (fun _ => h10.trans h20.symm) (fun h => (h rfl).elim)
      (fun _ => h12.trans h22.symm) hsh)
    hR12 hR22
    (r3_eq_off_local 2 (fun _ => hR10.trans hR20.symm) (fun _ => hR11.trans hR21.symm)
      (fun h => (h rfl).elim) hsh)
    ⟨hM1, hM1'⟩ ⟨hM2, hM2'⟩ (by simp [r3FalseBefore, hR10, hR11, h10])

/-- `S1 → S4`: the edge at the crossing `2` on the left and at the crossing `1` on the right. -/
private lemma r3PosDiff_eq_S1_S4 (h10 : sL₁ 0 = true) (h11 : sL₁ 1 = true) (h12 : sL₁ 2 = true)
    (h20 : sL₂ 0 = true) (h21 : sL₂ 1 = true) (h22 : sL₂ 2 = false) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  obtain ⟨hR10, hR11, hR12⟩ : r3PosSwapState sL₁ 0 = true ∧ r3PosSwapState sL₁ 1 = true ∧
    r3PosSwapState sL₁ 2 = true := r3PosSwapState_of_local h10 h11 h12
  obtain ⟨hR20, hR21, hR22⟩ : r3PosSwapState sL₂ 0 = true ∧ r3PosSwapState sL₂ 1 = false ∧
    r3PosSwapState sL₂ 2 = true := r3PosSwapState_of_local h20 h21 h22
  obtain ⟨-, -, hM1, hM1'⟩ := r3PosPortMatch_toPort_S1 hij v hsurv1 h10 h11 h12
  obtain ⟨hM2, hM2', -, -, -, -, -⟩ := r3PosPortMatch_toPort_S4 hij v hsurv2 h20 h21 h22
  exact r3PosDiff_eq_of_direct hij v hsurv1 hsurv2 2 1 h12 h22
    (r3_eq_off_local 2 (fun _ => h10.trans h20.symm) (fun _ => h11.trans h21.symm)
      (fun h => (h rfl).elim) hsh)
    hR11 hR21
    (r3_eq_off_local 1 (fun _ => hR10.trans hR20.symm) (fun h => (h rfl).elim)
      (fun _ => hR12.trans hR22.symm) hsh)
    ⟨hM1, hM1'⟩ ⟨hM2, hM2'⟩ (by simp [r3FalseBefore, hR10, h10, h11])

/-- `S3 → S6`: the edge at the crossing `0` on the left and at the crossing `1` on the right. -/
private lemma r3PosDiff_eq_S3_S6 (h10 : sL₁ 0 = true) (h11 : sL₁ 1 = false) (h12 : sL₁ 2 = true)
    (h20 : sL₂ 0 = false) (h21 : sL₂ 1 = false) (h22 : sL₂ 2 = true) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  obtain ⟨hR10, hR11, hR12⟩ : r3PosSwapState sL₁ 0 = true ∧ r3PosSwapState sL₁ 1 = true ∧
    r3PosSwapState sL₁ 2 = false := r3PosSwapState_of_local h10 h11 h12
  obtain ⟨hR20, hR21, hR22⟩ : r3PosSwapState sL₂ 0 = true ∧ r3PosSwapState sL₂ 1 = false ∧
    r3PosSwapState sL₂ 2 = false := r3PosSwapState_of_local h20 h21 h22
  obtain ⟨-, -, hM1, hM1', -, -⟩ := r3PosPortMatch_toPort_S3 hij v hsurv1 h10 h11 h12
  obtain ⟨hM2, hM2', -, -⟩ := r3PosPortMatch_toPort_S6 hij v hsurv2 h20 h21 h22
  exact r3PosDiff_eq_of_direct hij v hsurv1 hsurv2 0 1 h10 h20
    (r3_eq_off_local 0 (fun h => (h rfl).elim) (fun _ => h11.trans h21.symm)
      (fun _ => h12.trans h22.symm) hsh)
    hR11 hR21
    (r3_eq_off_local 1 (fun _ => hR10.trans hR20.symm) (fun h => (h rfl).elim)
      (fun _ => hR12.trans hR22.symm) hsh)
    ⟨hM1, hM1'⟩ ⟨hM2, hM2'⟩ (by simp [r3FalseBefore, hR10])

/-- `S4 → S5`: the edge at the crossing `1` on the left and at the crossing `0` on the right. -/
private lemma r3PosDiff_eq_S4_S5 (h10 : sL₁ 0 = true) (h11 : sL₁ 1 = true) (h12 : sL₁ 2 = false)
    (h20 : sL₂ 0 = true) (h21 : sL₂ 1 = false) (h22 : sL₂ 2 = false) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  obtain ⟨hR10, hR11, hR12⟩ : r3PosSwapState sL₁ 0 = true ∧ r3PosSwapState sL₁ 1 = false ∧
    r3PosSwapState sL₁ 2 = true := r3PosSwapState_of_local h10 h11 h12
  obtain ⟨hR20, hR21, hR22⟩ : r3PosSwapState sL₂ 0 = false ∧ r3PosSwapState sL₂ 1 = false ∧
    r3PosSwapState sL₂ 2 = true := r3PosSwapState_of_local h20 h21 h22
  obtain ⟨-, -, hM1, hM1', -, -, -⟩ := r3PosPortMatch_toPort_S4 hij v hsurv1 h10 h11 h12
  obtain ⟨hM2, hM2', -, -⟩ := r3PosPortMatch_toPort_S5 hij v hsurv2 h20 h21 h22
  exact r3PosDiff_eq_of_direct hij v hsurv1 hsurv2 1 0 h11 h21
    (r3_eq_off_local 1 (fun _ => h10.trans h20.symm) (fun h => (h rfl).elim)
      (fun _ => h12.trans h22.symm) hsh)
    hR10 hR20
    (r3_eq_off_local 0 (fun h => (h rfl).elim) (fun _ => hR11.trans hR21.symm)
      (fun _ => hR12.trans hR22.symm) hsh)
    ⟨hM1, hM1'⟩ ⟨hM2, hM2'⟩ (by simp [r3FalseBefore, h10])

/-- `S4 → S6`. On the left this is the induced component, through the resolution `(f, t, t)` and
its edge at the crossing `1`; on the right it is the edge `(t, f, t) → (t, f, f)` at the crossing
`2`. The circles of `(f, t, t)` on the left are matched with those of `(t, f, t)` on the right by
the transport followed by the port bijection. -/
private lemma r3PosDiff_eq_S4_S6 (h10 : sL₁ 0 = true) (h11 : sL₁ 1 = true) (h12 : sL₁ 2 = false)
    (h20 : sL₂ 0 = false) (h21 : sL₂ 1 = false) (h22 : sL₂ 2 = true) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  let wL := r3WordL i j 1 v; let wR := r3WordR i j 1 v; let specL := r3BigonSpecL hij 1 v
  let sL₂' : Fin wL.length → Bool := r3State2 true sL₁
  let sR₁ : Fin wR.length → Bool := r3PosSwapState sL₁
  let M4 := r3PosPortMatch hij v sL₁ hsurv1; let M6 := r3PosPortMatch hij v sL₂ hsurv2
  obtain ⟨hsR1_0, hsR1_1, hsR1_2⟩ : r3PosSwapState sL₁ 0 = true ∧
    r3PosSwapState sL₁ 1 = false ∧ r3PosSwapState sL₁ 2 = true :=
    r3PosSwapState_of_local h10 h11 h12
  obtain ⟨hsR2_0, hsR2_1, hsR2_2⟩ : r3PosSwapState sL₂ 0 = true ∧
    r3PosSwapState sL₂ 1 = false ∧ r3PosSwapState sL₂ 2 = false :=
    r3PosSwapState_of_local h20 h21 h22
  obtain ⟨hs2'_0, hs2'_1, hs2'_2, hs2'_sh⟩ := r3State2_local specL sL₁ h11
  -- The edge `(f, t, t) → (f, f, t)` on the left and the edge `(t, f, t) → (t, f, f)` on the right.
  have hstL : ∀ k, k ≠ (1 : Fin wL.length) → sL₂' k = sL₂ k :=
    r3_eq_off_local 1 (fun _ => hs2'_0.trans h20.symm) (fun h => (h rfl).elim)
      (fun _ => hs2'_2.trans h22.symm) (fun k => (hs2'_sh k).trans (hsh k))
  have hstR : ∀ k, k ≠ (2 : Fin wR.length) → sR₁ k = r3PosSwapState sL₂ k :=
    r3_eq_off_local 2 (fun _ => hsR1_0.trans hsR2_0.symm) (fun _ => hsR1_1.trans hsR2_1.symm)
      (fun h => (h rfl).elim) hsh
  let tr := r3Transport42Equiv specL h10 h11 h12
  let es : wL.closure.toPDCode.ResolvedCircle sL₂' ≃ wR.closure.toPDCode.ResolvedCircle sR₁ :=
    tr.symm.trans (r3PortResolvedCircleEquiv M4)
  have hes : R3PortCompat hij v es := r3Pos_S4_es_props hij v h10 h11 h12 M4
  obtain ⟨-, -, -, -, hM4_R20, hM4_R22, hM4_R4⟩ :=
    r3PosPortMatch_toPort_S4 hij v hsurv1 h10 h11 h12
  obtain ⟨-, -, hM6_10, hM6_12⟩ := r3PosPortMatch_toPort_S6 hij v hsurv2 h20 h21 h22
  -- The two arcs at the crossing `1` of `(f, t, t)` go to the two arcs at the crossing `2`.
  have hs_match : es (.inl ⟦wL.closure.crossing 1 0⟧) = .inl ⟦wR.closure.crossing 2 0⟧ ∧
      es (.inl ⟦wL.closure.crossing 1 2⟧) = .inl ⟦wR.closure.crossing 2 2⟧ := by
    refine ⟨?_, ?_⟩
    · have h10_eq : (⟦wL.closure.crossing 1 0⟧ : wL.closure.toPDCode.CrossingCircle sL₂') =
          ⟦r3PortL i j 1 v 2⟧ := rfl
      rw [congrArg Sum.inl h10_eq]
      have hR20 : (⟦wR.closure.crossing 2 0⟧ : wR.closure.toPDCode.CrossingCircle sR₁) =
          ⟦r3PortR i j 1 v 2⟧ := by
        have hreach := M4.hR_reach 2 0; rw [hM4_R20] at hreach; exact hreach
      exact (hes.left 2).trans (congrArg Sum.inl hR20).symm
    · have hsm2 : wL.closure.toPDCode.smoothingChoice sL₂' 2 = true :=
        (r3Pos_smoothingChoice_eq specL sL₂').right.right.trans hs2'_2
      have he12 : (⟦wL.closure.crossing 1 2⟧ : wL.closure.toPDCode.CrossingCircle sL₂') =
          ⟦wL.closure.crossing 2 0⟧ :=
        Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (r3WordL_edgePair_1_2 hij 1 v).symm))
      have h12_eq : (⟦wL.closure.crossing 1 2⟧ : wL.closure.toPDCode.CrossingCircle sL₂') =
          ⟦r3PortL i j 1 v 4⟧ :=
        he12.trans (r3_mk_eq_of_turn wL sL₂' 2 0 1 (by rw [hsm2, PDCode.slotSmoothing_true]; rfl))
      rw [congrArg Sum.inl h12_eq]
      have hR22 : (⟦wR.closure.crossing 2 2⟧ : wR.closure.toPDCode.CrossingCircle sR₁) =
          ⟦r3PortR i j 1 v 3⟧ := by
        have hreach := M4.hR_reach 2 2; rw [hM4_R22] at hreach; exact hreach
      have hRport4 : (⟦r3PortR i j 1 v 4⟧ : wR.closure.toPDCode.CrossingCircle sR₁) =
          ⟦r3PortR i j 1 v 3⟧ := by
        have hreach := M4.hR_reach (r3PortCoordR 4).fst (r3PortCoordR 4).snd
        rw [hM4_R4] at hreach; exact hreach
      exact (hes.left 4).trans ((congrArg Sum.inl hRport4).trans (congrArg Sum.inl hR22).symm)
  have hmain := r3Pos_d_eq_of_portCompat (K := K) hij v hes
    (r3PortResolvedCircleEquiv_portCompat M6) (r3State2L_reach_port hij v hs2'_0 hs2'_1 hs2'_2)
    (fun a sl => ⟨_, M6.hL_reach a sl⟩) hs2'_1 h21 hstL hsR1_2 hsR2_2 hstR hs_match
    ⟨r3PortResolvedCircleEquiv_local_eq M6 1 2 0 0 hM6_10,
      r3PortResolvedCircleEquiv_local_eq M6 1 2 2 2 hM6_12⟩
    (r3_card_false_lt_eq 2 1 (show r3FalseBefore (r3PosSwapState sL₁) 2 =
      r3FalseBefore (r3State2 true sL₁) 1 by simp [r3FalseBefore, hsR1_0, hsR1_1, hs2'_0]))
    (l₁ ∘ tr.symm) l₂
  have hlcomp : (l₁ ∘ tr.symm) ∘ es.symm = l₁ ∘ (r3PortResolvedCircleEquiv M4).symm := by
    funext C; dsimp only [es, Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
    rw [Equiv.symm_apply_apply]
  rw [hlcomp] at hmain
  -- On the right there is no induced component; on the left there is no direct component.
  have hnot4R : ¬(r3PosSwapState sL₁ 0 = true ∧ r3PosSwapState sL₁ 1 = true ∧
      r3PosSwapState sL₁ 2 = false) := fun h => absurd (hsR1_1.symm.trans h.right.left) (by decide)
  have hdirL0 : (braidAnnularDeformedComplex wL K).d ⟨sL₂, l₂⟩ ⟨sL₁, l₁⟩ = 0 :=
    braidAnnularDeformedComplex_d_eq_zero_of_not_edge wL (r3Pos_not_edge_of_false_true h12 h22)
  -- Unfold `r3PosDiff`: each entry is the sum of a direct and an induced component.
  dsimp only [R3PosDiffEq, r3PosDiff, Matrix.of_apply, r3PosBasisEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_right hnot4R, add_zero, dite_eq_left ⟨h10, h11, h12⟩, hdirL0, zero_add]
  exact hmain

/-- `S3 → S5`. On the left this is the edge `(t, f, t) → (t, f, f)` at the crossing `2`; on the
right it is the induced component, through the resolution `(f, t, t)` and its edge at the
crossing `1`. This is the mirror image of `r3PosDiff_eq_S4_S6`. -/
private lemma r3PosDiff_eq_S3_S5 (h10 : sL₁ 0 = true) (h11 : sL₁ 1 = false) (h12 : sL₁ 2 = true)
    (h20 : sL₂ 0 = true) (h21 : sL₂ 1 = false) (h22 : sL₂ 2 = false) :
    R3PosDiffEq K hij v hsurv1 hsurv2 := by
  let wL := r3WordL i j 1 v; let wR := r3WordR i j 1 v; let specR := r3BigonSpecR hij 1 v
  let sR₁ : Fin wR.length → Bool := r3PosSwapState sL₁
  let sR₂' : Fin wR.length → Bool := r3State2 true sR₁
  let M3 := r3PosPortMatch hij v sL₁ hsurv1; let M5 := r3PosPortMatch hij v sL₂ hsurv2
  obtain ⟨hsR1_0, hsR1_1, hsR1_2⟩ : sR₁ 0 = true ∧ sR₁ 1 = true ∧ sR₁ 2 = false :=
    r3PosSwapState_of_local h10 h11 h12
  obtain ⟨hsR2_0, hsR2_1, hsR2_2⟩ : r3PosSwapState sL₂ 0 = false ∧
    r3PosSwapState sL₂ 1 = false ∧ r3PosSwapState sL₂ 2 = true :=
    r3PosSwapState_of_local h20 h21 h22
  obtain ⟨hsR2'_0, hsR2'_1, hsR2'_2, hsR2'_sh⟩ := r3State2_local specR sR₁ hsR1_1
  -- The edge `(t, f, t) → (t, f, f)` on the left and the edge `(f, t, t) → (f, f, t)` on the right.
  have hstL : ∀ k, k ≠ (2 : Fin wL.length) → sL₁ k = sL₂ k :=
    r3_eq_off_local 2 (fun _ => h10.trans h20.symm) (fun _ => h11.trans h21.symm)
      (fun h => (h rfl).elim) hsh
  have hstR : ∀ k, k ≠ (1 : Fin wR.length) → sR₂' k = r3PosSwapState sL₂ k :=
    r3_eq_off_local 1 (fun _ => hsR2'_0.trans hsR2_0.symm) (fun h => (h rfl).elim)
      (fun _ => hsR2'_2.trans hsR2_2.symm) (fun k => (hsR2'_sh k).trans (hsh k))
  let tr := r3Transport42Equiv specR hsR1_0 hsR1_1 hsR1_2
  let es := (r3PortResolvedCircleEquiv M3).trans tr
  have hes : R3PortCompat hij v es := r3Pos_S3_es_props hij v hsR1_0 hsR1_1 hsR1_2 M3
  obtain ⟨-, -, -, -, hM3_L20, hM3_L22⟩ := r3PosPortMatch_toPort_S3 hij v hsurv1 h10 h11 h12
  obtain ⟨-, -, hM5_20, hM5_22⟩ := r3PosPortMatch_toPort_S5 hij v hsurv2 h20 h21 h22
  -- The two arcs at the crossing `2` go to the two arcs at the crossing `1` of `(f, t, t)`.
  have hs_match : es (.inl ⟦wL.closure.crossing 2 0⟧) = .inl ⟦wR.closure.crossing 1 0⟧ ∧
      es (.inl ⟦wL.closure.crossing 2 2⟧) = .inl ⟦wR.closure.crossing 1 2⟧ := by
    obtain ⟨-, hsm1', hsm2'⟩ := r3Pos_smoothingChoice_eq specR sR₂'
    have hsm1 : wR.closure.toPDCode.smoothingChoice sR₂' 1 = true := hsm1'.trans hsR2'_1
    have hsm2 : wR.closure.toPDCode.smoothingChoice sR₂' 2 = true := hsm2'.trans hsR2'_2
    refine ⟨?_, ?_⟩
    · have hL20 : (⟦wL.closure.crossing 2 0⟧ : wL.closure.toPDCode.CrossingCircle sL₁) =
          ⟦r3PortL i j 1 v 4⟧ := by
        have hreach := M3.hL_reach 2 0; rw [hM3_L20] at hreach; exact hreach
      rw [congrArg Sum.inl hL20, hes.left 4]
      have he11 : (⟦wR.closure.crossing 1 1⟧ : wR.closure.toPDCode.CrossingCircle sR₂') =
          ⟦wR.closure.crossing 2 3⟧ :=
        Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (r3WordR_edgePair_1_1 hij 1 v).symm))
      have hR10 : (⟦wR.closure.crossing 1 0⟧ : wR.closure.toPDCode.CrossingCircle sR₂') =
          ⟦r3PortR i j 1 v 4⟧ :=
        (r3_mk_eq_of_turn wR sR₂' 1 0 1 (by rw [hsm1, PDCode.slotSmoothing_true]; rfl)).trans
          (he11.trans
            (r3_mk_eq_of_turn wR sR₂' 2 3 2 (by rw [hsm2, PDCode.slotSmoothing_true]; rfl)))
      exact (congrArg Sum.inl hR10).symm
    · have hL22 : (⟦wL.closure.crossing 2 2⟧ : wL.closure.toPDCode.CrossingCircle sL₁) =
          ⟦r3PortL i j 1 v 0⟧ := by
        have hreach := M3.hL_reach 2 2; rw [hM3_L22] at hreach; exact hreach
      rw [congrArg Sum.inl hL22, hes.left 0]
      have hR12 : (⟦wR.closure.crossing 1 2⟧ : wR.closure.toPDCode.CrossingCircle sR₂') =
          ⟦r3PortR i j 1 v 0⟧ :=
        r3_mk_eq_of_turn wR sR₂' 1 2 3 (by rw [hsm1, PDCode.slotSmoothing_true]; rfl)
      exact (congrArg Sum.inl hR12).symm
  have hmain := r3Pos_d_eq_of_portCompat (K := K) hij v hes
    (r3PortResolvedCircleEquiv_portCompat M5) (fun a sl => ⟨_, M3.hL_reach a sl⟩)
    (fun a sl => ⟨_, M5.hL_reach a sl⟩) h12 h22 hstL hsR2'_1 hsR2_1 hstR hs_match
    ⟨r3PortResolvedCircleEquiv_local_eq M5 2 1 0 0 hM5_20,
      r3PortResolvedCircleEquiv_local_eq M5 2 1 2 2 hM5_22⟩
    (r3_card_false_lt_eq 1 2 (show r3FalseBefore (r3State2 true sR₁) 1 = r3FalseBefore sL₁ 2 by
      simp [r3FalseBefore, hsR2'_0, h10, h11])) l₁ l₂
  -- On the left there is no induced component; on the right there is no direct component.
  have hnot4L : ¬(sL₁ 0 = true ∧ sL₁ 1 = true ∧ sL₁ 2 = false) :=
    fun h => absurd (h11.symm.trans h.right.left) (by decide)
  have hdirR0 : (braidAnnularDeformedComplex wR K).d
      ⟨r3PosSwapState sL₂, l₂ ∘ (r3PortResolvedCircleEquiv M5).symm⟩
      ⟨r3PosSwapState sL₁, l₁ ∘ (r3PortResolvedCircleEquiv M3).symm⟩ = 0 :=
    braidAnnularDeformedComplex_d_eq_zero_of_not_edge wR
      (r3Pos_not_edge_of_false_true (a := 2) hsR1_2 hsR2_2)
  -- Unfold `r3PosDiff`: each entry is the sum of a direct and an induced component.
  dsimp only [R3PosDiffEq, r3PosDiff, Matrix.of_apply, r3PosBasisEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_right hnot4L, dite_eq_left ⟨hsR1_0, hsR1_1, hsR1_2⟩, add_zero]
  -- Expose the direct component on the right.
  change (braidAnnularDeformedComplex wR K).d _ _ + _ = _
  rw [hdirR0, zero_add]
  exact hmain

omit hsh

/-- The two reduced differentials agree under `r3PosBasisEquiv`. -/
private lemma r3PosDiff_eq (r₂ r₁ : r3PosR2 (r3WordL i j 1 v)) :
    r3PosDiff K (r3BigonSpecR hij 1 v) (r3PosBasisEquiv hij v r₂) (r3PosBasisEquiv hij v r₁) =
      r3PosDiff K (r3BigonSpecL hij 1 v) r₂ r₁ := by
  rcases r₁ with ⟨⟨sL₁, l₁⟩, hsurv1⟩
  rcases r₂ with ⟨⟨sL₂, l₂⟩, hsurv2⟩
  by_cases hloc : sL₁ 0 = sL₂ 0 ∧ sL₁ 1 = sL₂ 1 ∧ sL₁ 2 = sL₂ 2
  · exact r3PosDiff_eq_same_local hij v hsurv1 hsurv2 hloc.left hloc.right.left hloc.right.right
  by_cases hsh : ∀ k : Fin v.length, sL₁ (r3Sh k) = sL₂ (r3Sh k)
  swap
  · -- The states differ at a local crossing and at a crossing of `v`: both entries vanish.
    exact r3PosDiff_eq_of_not_conn hij v hsurv1 hsurv2 hloc fun h => (hsh h).elim
  -- The 25 pairs of surviving local resolutions: the six kinds of components listed above, and
  -- the pairs for which `r3LocalConn` fails on both sides, where both entries vanish.
  obtain ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ |
      ⟨h10, h11, h12⟩ := r3PosSurv_cases (s := sL₁) hsurv1 <;>
    obtain ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩ |
      ⟨h20, h21, h22⟩ := r3PosSurv_cases (s := sL₂) hsurv2 <;>
    first
    | exact r3PosDiff_eq_S1_S3 hij v hsurv1 hsurv2 hsh h10 h11 h12 h20 h21 h22
    | exact r3PosDiff_eq_S1_S4 hij v hsurv1 hsurv2 hsh h10 h11 h12 h20 h21 h22
    | exact r3PosDiff_eq_S3_S5 hij v hsurv1 hsurv2 hsh h10 h11 h12 h20 h21 h22
    | exact r3PosDiff_eq_S3_S6 hij v hsurv1 hsurv2 hsh h10 h11 h12 h20 h21 h22
    | exact r3PosDiff_eq_S4_S5 hij v hsurv1 hsurv2 hsh h10 h11 h12 h20 h21 h22
    | exact r3PosDiff_eq_S4_S6 hij v hsurv1 hsurv2 hsh h10 h11 h12 h20 h21 h22
    | exact r3PosDiff_eq_of_not_conn hij v hsurv1 hsurv2 hloc fun _ => by
        rw [h10, h11, h12, h20, h21, h22]; exact ⟨rfl, rfl⟩

end R3PosDiffHelpers

/-- **The braid relation**: for `j = i + 1` the complexes of the words `σ_i σ_j σ_i v` and
`σ_j σ_i σ_j v`, with differential `d_Kh^0 + β d_Kh^{-2}`, are homotopy equivalent as triply
graded complexes. Each side is reduced to the five resolutions without a small circle
(`r3PosReduceBundle`), and the two reduced complexes are isomorphic (`r3PosBasisEquiv`,
`r3PosDiff_eq`). -/
def braidAnnularDeformedComplexR3PosHomotopyEquiv (K : Type) [CommRing K]
    {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) (v : BraidWord n) :
    GradedFreePolyComplex.HomotopyEquiv
      (braidAnnularDeformedComplex ((i, 1) :: (j, 1) :: (i, 1) :: v) K)
      (braidAnnularDeformedComplex ((j, 1) :: (i, 1) :: (j, 1) :: v) K) := by
  let wL := r3WordL i j 1 v
  let wR := r3WordR i j 1 v
  obtain ⟨CL, heL, eL, hCLh, hCLq, hCLa, hCLd⟩ := r3PosReduceBundle K (r3BigonSpecL hij 1 v)
  obtain ⟨CR, heR, eR, hCRh, hCRq, hCRa, hCRd⟩ := r3PosReduceBundle K (r3BigonSpecR hij 1 v)
  let eB : CL.Basis ≃ CR.Basis := (eL.trans (r3PosBasisEquiv hij v)).trans eR.symm
  have hhDeg : ∀ b : CL.Basis, CR.hDeg (eB b) = CL.hDeg b := fun b => by
    have hb : b = eL.symm (eL b) := (Equiv.symm_apply_apply eL b).symm
    conv_rhs => rw [hb]
    dsimp only [eB, Equiv.trans_apply]
    rw [hCRh, hCLh]
    rcases eL b with ⟨⟨sL, lL⟩, hsurv⟩
    -- Unfold `hDeg` to `stateCochainDegree`.
    change wR.closure.stateCochainDegree (r3PosSwapState sL) = wL.closure.stateCochainDegree sL
    rw [OrientedPDCode.stateCochainDegree_def, OrientedPDCode.stateCochainDegree_def]
    have hcard : #{k : Fin wR.length | r3PosSwapState sL k = false} =
        #{k : Fin wL.length | sL k = false} := r3PosSwapState_false_card sL
    rw [hcard, r3Pos_negCount_eq (i := i) (j := j) v]
  have hqDeg : ∀ b : CL.Basis, CR.qDeg (eB b) = CL.qDeg b := fun b => by
    have hb : b = eL.symm (eL b) := (Equiv.symm_apply_apply eL b).symm
    conv_rhs => rw [hb]
    dsimp only [eB, Equiv.trans_apply]
    rw [hCRq, hCLq]
    rcases eL b with ⟨⟨sL, lL⟩, hsurv⟩
    -- Unfold `qDeg` to `enhancedQuantumDegree`.
    change wR.closure.enhancedQuantumDegree
        ⟨r3PosSwapState sL, lL ∘ (r3PortResolvedCircleEquiv (r3PosPortMatch hij v sL hsurv)).symm⟩ =
      wL.closure.enhancedQuantumDegree ⟨sL, lL⟩
    simp only [OrientedPDCode.enhancedQuantumDegree_def]
    have hqLab : Khovanov.labelingQuantumDegree _
        (lL ∘ (r3PortResolvedCircleEquiv (r3PosPortMatch hij v sL hsurv)).symm) =
        Khovanov.labelingQuantumDegree _ lL := by
      rw [Khovanov.labelingQuantumDegree_def, Khovanov.labelingQuantumDegree_def]
      exact (Fintype.sum_equiv (r3PortResolvedCircleEquiv (r3PosPortMatch hij v sL hsurv)) _ _
        fun _ => by simp).symm
    have hqShift : wR.closure.stateQuantumShift (r3PosSwapState sL) =
        wL.closure.stateQuantumShift sL := by
      obtain ⟨SL, hSL⟩ := PDCode.cubeState_bijective.surjective sL
      obtain ⟨SR, hSR⟩ := PDCode.cubeState_bijective.surjective
        (r3PosSwapState sL : Fin wR.length → Bool)
      have hcard : #SR = #SL := by
        have h1 : #SR = #{k : Fin wR.length | r3PosSwapState sL k = false} := by
          rw [← hSR]; congr 1; ext k; simp [PDCode.cubeState_apply]
        have h2 : #SL = #{k : Fin wL.length | sL k = false} := by
          rw [← hSL]; congr 1; ext k; simp [PDCode.cubeState_apply]
        rw [h1, h2]; exact r3PosSwapState_false_card sL
      rw [← hSR, ← hSL, OrientedPDCode.stateQuantumShift_cubeState,
        OrientedPDCode.stateQuantumShift_cubeState, hcard,
        r3Pos_posCount_eq (i := i) (j := j) v, r3Pos_negCount_eq (i := i) (j := j) v]
    rw [hqLab, hqShift]
  have haDeg : ∀ b : CL.Basis, CR.aDeg (eB b) = CL.aDeg b := fun b => by
    have hb : b = eL.symm (eL b) := (Equiv.symm_apply_apply eL b).symm
    conv_rhs => rw [hb]
    dsimp only [eB, Equiv.trans_apply]
    rw [hCRa, hCLa]
    rcases eL b with ⟨⟨sL, lL⟩, hsurv⟩
    -- Unfold `aDeg` to `labelingAnnularDegree`.
    change (braidAnnularCut wR).labelingAnnularDegree (r3PosSwapState sL)
        (lL ∘ (r3PortResolvedCircleEquiv (r3PosPortMatch hij v sL hsurv)).symm) =
      (braidAnnularCut wL).labelingAnnularDegree sL lL
    unfold AnnularCut.labelingAnnularDegree
    refine (Fintype.sum_equiv (r3PortResolvedCircleEquiv (r3PosPortMatch hij v sL hsurv)) _ _
      fun C => ?_).symm
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply, r3PortResolvedCircleEquiv_circleEssential]
  have hdEq : ∀ b₂ b₁ : CL.Basis, CR.d (eB b₂) (eB b₁) = CL.d b₂ b₁ := fun b₂ b₁ => by
    have hb1 : b₁ = eL.symm (eL b₁) := (Equiv.symm_apply_apply eL b₁).symm
    have hb2 : b₂ = eL.symm (eL b₂) := (Equiv.symm_apply_apply eL b₂).symm
    conv_rhs => rw [hb1, hb2]
    dsimp only [eB, Equiv.trans_apply]
    rw [hCRd, hCLd]
    exact r3PosDiff_eq hij v (eL b₂) (eL b₁)
  exact heL.trans
    ((GradedFreePolyComplex.isoOfBasisEquiv eB hhDeg hqDeg haDeg hdEq).toHomotopyEquiv.trans
      heR.symm)

end BraidRelation

end Papers.arxiv_1505_04484
