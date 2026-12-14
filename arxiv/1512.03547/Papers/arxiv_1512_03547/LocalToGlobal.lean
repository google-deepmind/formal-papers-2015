module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Babai, "Graph Isomorphism in
   Quasipolynomial Time", arXiv:1512.03547 (v2), https://arxiv.org/abs/1512.03547. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_03547.Hypergraph
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Section 7.9: Local-to-Global Symmetry for Uniform Hypergraphs

Section 7.9 (`main.tex:4077–4211`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `inducedHyp`: the induced subhypergraph `H[K] = {E ∈ H | E ⊆ K}` on a vertex subset `K`.
- `lem_stepsym`: Lemma `lem:stepsym` (Exchange/augment) — if `H` is a `t`-uniform hypergraph on
  `A ∪ B` (`A ∩ B = ∅`, `1 ≤ |B|`, `(t + 1) |B| < |A|`) with `Sym(A) ≤ Aut(H)` such that for every
  `x ∈ A` there exists `u ∈ B` with `Sym((A \ {x}) ∪ {u}) ≤ Aut(H - x)`, then there exists `v ∈ B`
  with `Sym(A ∪ {v}) ≤ Aut(H)`.
- `lem_local_to_global`: Lemma `lem:local-to-global` (Local-to-Global Symmetry) — if every induced
  subhypergraph of a `t`-uniform hypergraph `H` (`t ≥ 2`) on `ℓ = max (t + 3) ((t + 2)(t + 3)s)`
  vertices has symmetry defect at most `s`, then `H` itself has symmetry defect at most `s`.
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

variable {V : Type*} [DecidableEq V]

/-- The induced subhypergraph `H[K] = {E ∈ H | E ⊆ K}` on a vertex subset `K ⊆ V`. -/
def inducedHyp (H : Finset (Finset V)) (K : Finset V) : Finset (Finset V) :=
  H.filter fun E ↦ E ⊆ K

theorem mem_inducedHyp {H : Finset (Finset V)} {K E : Finset V} :
    E ∈ inducedHyp H K ↔ E ∈ H ∧ E ⊆ K := by
  simp [inducedHyp]

theorem inducedHyp_univ [Fintype V] (H : Finset (Finset V)) :
    inducedHyp H Finset.univ = H := by
  ext E
  simp [inducedHyp]

/-- For an involution `σ` (such as a transposition), `σ ∈ hypAut H` follows from one-sided closure
`E ∈ H → E.image σ ∈ H`. -/
private theorem swap_mem_hypAut_of_forall {H : Finset (Finset V)} {a b : V}
    (h : ∀ E ∈ H, E.image (swap a b) ∈ H) : swap a b ∈ hypAut H := by
  rw [mem_hypAut]
  intro E
  refine ⟨fun hE ↦ ?_, h E⟩
  have h2 := h _ hE
  rwa [image_image, show (swap a b : V → V) ∘ swap a b = id by ext x; simp, image_id] at h2

/-- If `StronglySymmetrical G X` and `StronglySymmetrical G Y` and `X ∩ Y` is nonempty, then
`StronglySymmetrical G (X ∪ Y)`. -/
private theorem stronglySymmetrical_union {G : Subgroup (Perm V)} {X Y : Finset V}
    (hX : StronglySymmetrical G X) (hY : StronglySymmetrical G Y)
    (hXY : (X ∩ Y).Nonempty) : StronglySymmetrical G (X ∪ Y) := by
  rw [stronglySymmetrical_def] at hX hY ⊢
  refine ⟨le_trans hX.1 (card_le_card subset_union_left), fun a ha b hb hab ↦ ?_⟩
  obtain ⟨w, hw⟩ := hXY
  have hwX : w ∈ X := (mem_inter.mp hw).1
  have hwY : w ∈ Y := (mem_inter.mp hw).2
  rcases mem_union.mp ha with haX | haY <;> rcases mem_union.mp hb with hbX | hbY
  · exact hX.2 a haX b hbX hab
  · by_cases haw : a = w
    · subst haw; exact hY.2 a hwY b hbY hab
    · by_cases hbw : b = w
      · subst hbw; exact hX.2 a haX b hwX hab
      · have h1 := strongTwins_iff.mp (hX.2 a haX w hwX haw)
        have h2 := strongTwins_iff.mp (hY.2 w hwY b hbY (Ne.symm hbw))
        refine strongTwins_iff.mpr ⟨hab, ?_⟩
        have hswap : swap a b = swap a w * swap w b * swap a w := by
          ext z; simp only [Perm.mul_apply, swap_apply_def]; grind
        rw [hswap]
        exact G.mul_mem (G.mul_mem h1.2 h2.2) h1.2
  · by_cases haw : a = w
    · subst haw; exact hX.2 a hwX b hbX hab
    · by_cases hbw : b = w
      · subst hbw; exact hY.2 a haY b hwY hab
      · have h1 := strongTwins_iff.mp (hY.2 a haY w hwY haw)
        have h2 := strongTwins_iff.mp (hX.2 w hwX b hbX (Ne.symm hbw))
        refine strongTwins_iff.mpr ⟨hab, ?_⟩
        have hswap : swap a b = swap a w * swap w b * swap a w := by
          ext z; simp only [Perm.mul_apply, swap_apply_def]; grind
        rw [hswap]
        exact G.mul_mem (G.mul_mem h1.2 h2.2) h1.2
  · exact hY.2 a haY b hbY hab

/-- A transposition supported on `K'` that belongs to `hypAut (inducedHyp H K)` also belongs to
`hypAut (inducedHyp H K')` when `K' ⊆ K`. -/
private theorem swap_mem_hypAut_inducedHyp_mono {H : Finset (Finset V)} {K K' : Finset V}
    {a b : V} (hK' : K' ⊆ K) (ha : a ∈ K') (hb : b ∈ K')
    (hswap : swap a b ∈ hypAut (inducedHyp H K)) :
    swap a b ∈ hypAut (inducedHyp H K') := by
  apply swap_mem_hypAut_of_forall
  intro E hE
  rw [mem_inducedHyp] at hE ⊢
  have hEK : E ∈ inducedHyp H K := mem_inducedHyp.mpr ⟨hE.1, hE.2.trans hK'⟩
  have himg := (mem_hypAut.mp hswap E).mpr hEK
  refine ⟨(mem_inducedHyp.mp himg).1, ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  rw [swap_apply_def]
  split_ifs
  · exact hb
  · exact ha
  · exact hE.2 hw

/-- **Lemma `lem:stepsym` (Exchange/augment).** Let `H` be a `t`-uniform hypergraph supported on
`A ∪ B` with `A ∩ B = ∅`, `1 ≤ |B|`, and `(t + 1) * |B| < |A|`. Assume `Sym(A) ≤ Aut(H)`, and
assume that for every `x ∈ A` there exists `u ∈ B` such that `Sym((A \ {x}) ∪ {u}) ≤ Aut(H - x)`.
Then there exists `v ∈ B` such that `Sym(A ∪ {v}) ≤ Aut(H)`. -/
theorem lem_stepsym {t : ℕ} {H : Finset (Finset V)} {A B : Finset V}
    (hunif : ∀ E ∈ H, #E = t) (hsupp : ∀ E ∈ H, E ⊆ A ∪ B)
    (hdisj : Disjoint A B) (hA : (t + 1) * #B < #A)
    (hSymA : StronglySymmetrical (hypAut H) A)
    (haug : ∀ x ∈ A, ∃ u ∈ B,
      StronglySymmetrical (hypAut (inducedHyp H ((A ∪ B).erase x)))
        (insert u (A.erase x))) :
    ∃ v ∈ B, StronglySymmetrical (hypAut H) (insert v A) := by
  classical
  have hf_ex : ∀ x : V, ∃ u : V, x ∈ A → u ∈ B ∧
      StronglySymmetrical (hypAut (inducedHyp H ((A ∪ B).erase x)))
        (insert u (A.erase x)) := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨u, huB, huS⟩ := haug x hx
      exact ⟨u, fun _ ↦ ⟨huB, huS⟩⟩
    · exact ⟨x, fun h ↦ (hx h).elim⟩
  choose f hf using hf_ex
  have hmaps : ∀ x ∈ A, f x ∈ B := fun x hx ↦ (hf x hx).1
  obtain ⟨v, hvB, hv_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps (by rwa [mul_comm])
  rw [stronglySymmetrical_def] at hSymA
  refine ⟨v, hvB, (stronglySymmetrical_def _).mpr
    ⟨le_trans hSymA.1 (card_le_card (subset_insert v A)), ?_⟩⟩
  have hswap_av : ∀ a ∈ A, swap a v ∈ hypAut H := by
    intro a haA
    apply swap_mem_hypAut_of_forall
    intro E hE
    have hEa_card : #(insert a E) ≤ t + 1 := by
      calc #(insert a E) ≤ #E + 1 := card_insert_le a E
        _ = t + 1 := by rw [hunif E hE]
    have hdiff_pos : 0 < #((A.filter fun x ↦ f x = v) \ insert a E) := by
      have hsub := card_sdiff_add_card_inter (A.filter fun x ↦ f x = v) (insert a E)
      have hinter : #((A.filter fun x ↦ f x = v) ∩ insert a E) ≤ #(insert a E) :=
        card_le_card inter_subset_right
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hdiff_pos
    rw [mem_sdiff, mem_filter, mem_insert] at hy
    obtain ⟨⟨hyA, hfy⟩, hy_not⟩ := hy
    push Not at hy_not
    obtain ⟨hya, hyE⟩ := hy_not
    have hSym_y := (hf y hyA).2
    rw [hfy, stronglySymmetrical_def] at hSym_y
    have ha_in : a ∈ insert v (A.erase y) := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hya, haA⟩)
    have hv_in : v ∈ insert v (A.erase y) := mem_insert_self v _
    have hav : a ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hvB)
    have hswap_y : swap a v ∈ hypAut (inducedHyp H ((A ∪ B).erase y)) :=
      (strongTwins_iff.mp (hSym_y.2 a ha_in v hv_in hav)).2
    have hE_ind : E ∈ inducedHyp H ((A ∪ B).erase y) := by
      rw [mem_inducedHyp]
      refine ⟨hE, fun z hz ↦ mem_erase.mpr ⟨fun hzy ↦ hyE (hzy ▸ hz), hsupp E hE hz⟩⟩
    exact (mem_inducedHyp.mp ((mem_hypAut.mp hswap_y E).mpr hE_ind)).1
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | haA <;> rcases mem_insert.mp hb with rfl | hbA
  · exact (hab rfl).elim
  · rw [strongTwins_iff]
    refine ⟨hab, ?_⟩
    rw [swap_comm]
    exact hswap_av b hbA
  · exact strongTwins_iff.mpr ⟨hab, hswap_av a haA⟩
  · exact hSymA.2 a haA b hbA hab

/-- **Lemma `lem:local-to-global` (Local-to-global symmetry).** Let `s ≥ 0`, `t ≥ 2`, and
`ℓ = max (t + 3) ((t + 2) * (t + 3) * s)`. Let `H` be a `t`-uniform hypergraph on a finite vertex
set `V` with `|V| ≥ ℓ`. If every induced subhypergraph `H[L]` on `|L| = ℓ` vertices has a subset
`S ⊆ L` of size `|S| ≤ s` whose complement `L \ S` is strongly symmetrical in `H[L]`, then `H`
has a subset `S ⊆ V` of size `|S| ≤ s` whose complement `Sᶜ` is strongly symmetrical in `H`
(so `H` has symmetry defect at most `s`). -/
theorem lem_local_to_global [Fintype V] {s t : ℕ} (ht : 2 ≤ t)
    {H : Finset (Finset V)} (hunif : ∀ E ∈ H, #E = t)
    (hcard : max (t + 3) ((t + 2) * (t + 3) * s) ≤ Fintype.card V)
    (hloc : ∀ L : Finset V, #L = max (t + 3) ((t + 2) * (t + 3) * s) →
      ∃ S ⊆ L, #S ≤ s ∧ StronglySymmetrical (hypAut (inducedHyp H L)) (L \ S)) :
    ∃ S : Finset V, #S ≤ s ∧ StronglySymmetrical (hypAut H) Sᶜ := by
  classical
  set ℓ := max (t + 3) ((t + 2) * (t + 3) * s) with hℓ_def
  have hℓ_t3 : t + 3 ≤ ℓ := le_max_left _ _
  have hℓ_s : (t + 2) * (t + 3) * s ≤ ℓ := le_max_right _ _
  have hCk : ∀ k : ℕ, ℓ ≤ k → k ≤ Fintype.card V →
      ∀ K : Finset V, #K = k →
        ∃ S ⊆ K, #S ≤ s ∧ StronglySymmetrical (hypAut (inducedHyp H K)) (K \ S) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _ K hK
      exact hloc K hK
    | succ m hm ih =>
      intro hmV K hK
      have hm_le : m ≤ Fintype.card V := Nat.le_of_succ_le hmV
      have hsub : ∀ x ∈ K, ∃ S ⊆ K.erase x, #S ≤ s ∧
          StronglySymmetrical (hypAut (inducedHyp H (K.erase x))) (K.erase x \ S) := by
        intro x hx
        exact ih hm_le (K.erase x) (by rw [card_erase_of_mem hx, hK]; omega)
      have hS_ex : ∀ x : V, ∃ S : Finset V, x ∈ K → S ⊆ K.erase x ∧ #S ≤ s ∧
          StronglySymmetrical (hypAut (inducedHyp H (K.erase x))) (K.erase x \ S) := by
        intro x
        by_cases hx : x ∈ K
        · obtain ⟨S, hS1, hS2, hS3⟩ := hsub x hx
          exact ⟨S, fun _ ↦ ⟨hS1, hS2, hS3⟩⟩
        · exact ⟨∅, fun h ↦ (hx h).elim⟩
      choose Sx hSx using hS_ex
      -- Pick a subset `X ⊆ K` of size `t + 3`.
      have hX_le : t + 3 ≤ #K := by omega
      obtain ⟨X, hXK, hXcard⟩ := exists_subset_card_eq hX_le
      let U : Finset V := X.biUnion Sx
      have hUK : U ⊆ K := by
        intro z hz
        obtain ⟨x, hxX, hzx⟩ := mem_biUnion.mp hz
        exact (erase_subset x K) ((hSx x (hXK hxX)).1 hzx)
      have hUcard : #U ≤ (t + 3) * s := by
        calc #U ≤ ∑ x ∈ X, #(Sx x) := card_biUnion_le
          _ ≤ ∑ _x ∈ X, s := sum_le_sum fun x hx ↦ (hSx x (hXK hx)).2.1
          _ = #X * s := by simp
          _ = (t + 3) * s := by rw [hXcard]
      -- Claim 1: `StronglySymmetrical (hypAut (inducedHyp H K)) (K \ U)`.
      have hKU_card : 2 ≤ #(K \ U) := by
        have : #(K \ U) = #K - #U := card_sdiff_of_subset hUK
        have h1 : (t + 3) * s + 2 ≤ m + 1 := by
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · simp; omega
          · have : (t + 3) * s + 2 ≤ (t + 2) * (t + 3) * s := by nlinarith
            omega
        omega
      have hSymU : StronglySymmetrical (hypAut (inducedHyp H K)) (K \ U) := by
        rw [stronglySymmetrical_def]
        refine ⟨hKU_card, fun u hu v hv huv ↦ strongTwins_iff.mpr ⟨huv, ?_⟩⟩
        apply swap_mem_hypAut_of_forall
        intro E hE
        rw [mem_inducedHyp] at hE ⊢
        have hEuv_card : #(insert u (insert v E)) ≤ t + 2 := by
          calc #(insert u (insert v E)) ≤ #(insert v E) + 1 := card_insert_le _ _
            _ ≤ #E + 1 + 1 := by gcongr; exact card_insert_le _ _
            _ = t + 2 := by rw [hunif E hE.1]
        have hdiff_pos : 0 < #(X \ insert u (insert v E)) := by
          have := card_sdiff_add_card_inter X (insert u (insert v E))
          have : #(X ∩ insert u (insert v E)) ≤ #(insert u (insert v E)) :=
            card_le_card inter_subset_right
          omega
        obtain ⟨x, hx⟩ := card_pos.mp hdiff_pos
        rw [mem_sdiff, mem_insert, mem_insert] at hx
        obtain ⟨hxX, hx_not⟩ := hx
        push Not at hx_not
        obtain ⟨hxu, hxv, hxE⟩ := hx_not
        have hxK : x ∈ K := hXK hxX
        have hu_in : u ∈ K.erase x \ Sx x := by
          rw [mem_sdiff, mem_erase]
          refine ⟨⟨Ne.symm hxu, (mem_sdiff.mp hu).1⟩, fun h ↦ (mem_sdiff.mp hu).2 ?_⟩
          exact mem_biUnion.mpr ⟨x, hxX, h⟩
        have hv_in : v ∈ K.erase x \ Sx x := by
          rw [mem_sdiff, mem_erase]
          refine ⟨⟨Ne.symm hxv, (mem_sdiff.mp hv).1⟩, fun h ↦ (mem_sdiff.mp hv).2 ?_⟩
          exact mem_biUnion.mpr ⟨x, hxX, h⟩
        have hswap_x : swap u v ∈ hypAut (inducedHyp H (K.erase x)) :=
          (strongTwins_iff.mp ((stronglySymmetrical_def _).mp (hSx x hxK).2.2 |>.2
            u hu_in v hv_in huv)).2
        have hE_x : E ∈ inducedHyp H (K.erase x) := by
          rw [mem_inducedHyp]
          exact ⟨hE.1, fun z hz ↦ mem_erase.mpr ⟨fun hzx ↦ hxE (hzx ▸ hz), hE.2 hz⟩⟩
        have himg := mem_inducedHyp.mp ((mem_hypAut.mp hswap_x E).mpr hE_x)
        exact ⟨himg.1, himg.2.trans (erase_subset x K)⟩
      -- Pick a minimal `B ⊆ U` with `StronglySymmetrical (hypAut (inducedHyp H K)) (K \ B)`.
      let P : Finset V → Prop := fun B ↦
        B ⊆ U ∧ StronglySymmetrical (hypAut (inducedHyp H K)) (K \ B)
      have hU_P : P U := ⟨Subset.rfl, hSymU⟩
      let cands := U.powerset.filter fun B ↦
        StronglySymmetrical (hypAut (inducedHyp H K)) (K \ B)
      have hcands_ne : cands.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hSymU⟩⟩
      obtain ⟨B, hB_mem, hB_min⟩ := exists_min_image cands Finset.card hcands_ne
      rw [mem_filter, mem_powerset] at hB_mem
      obtain ⟨hBU, hSymB⟩ := hB_mem
      have hBK : B ⊆ K := hBU.trans hUK
      -- Claim 2: `#B ≤ s`.
      by_cases hBs : #B ≤ s
      · exact ⟨B, hBK, hBs, hSymB⟩
      · exfalso
        push Not at hBs
        have hBpos : 1 ≤ #B := by omega
        set A := K \ B with hA_def
        have hAB_disj : Disjoint A B := sdiff_disjoint
        have hAB_union : A ∪ B = K := sdiff_union_of_subset hBK
        have hBcard_le : #B ≤ (t + 3) * s := (card_le_card hBU).trans hUcard
        have hAcard : (t + 1) * #B < #A := by
          have h1 : #A + #B = #K := by
            rw [← card_union_of_disjoint hAB_disj, hAB_union]
          have h2 : (t + 2) * #B ≤ ℓ :=
            le_trans (Nat.mul_le_mul_left (t + 2) hBcard_le) (by simpa [mul_assoc] using hℓ_s)
          nlinarith
        -- Claim 3: verify the augmentation hypothesis of `lem_stepsym`.
        have haug : ∀ x ∈ A, ∃ u ∈ B,
            StronglySymmetrical (hypAut (inducedHyp (inducedHyp H K) ((A ∪ B).erase x)))
              (insert u (A.erase x)) := by
          intro x hxA
          have hxK : x ∈ K := (mem_sdiff.mp hxA).1
          have hxB : x ∉ B := (mem_sdiff.mp hxA).2
          have hSx_card : #(Sx x) ≤ s := (hSx x hxK).2.1
          have hBsdiff : 0 < #(B \ Sx x) := by
            have := card_sdiff_add_card_inter B (Sx x)
            have : #(B ∩ Sx x) ≤ #(Sx x) := card_le_card inter_subset_right
            omega
          obtain ⟨u, hu⟩ := card_pos.mp hBsdiff
          rw [mem_sdiff] at hu
          obtain ⟨huB, huSx⟩ := hu
          refine ⟨u, huB, ?_⟩
          have hind_eq : inducedHyp (inducedHyp H K) ((A ∪ B).erase x) =
              inducedHyp H (K.erase x) := by
            rw [hAB_union]
            ext E
            simp only [mem_inducedHyp]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (erase_subset x K)⟩, h2⟩⟩
          rw [hind_eq]
          have hSym1 : StronglySymmetrical (hypAut (inducedHyp H (K.erase x)))
              (K.erase x \ Sx x) := (hSx x hxK).2.2
          have hSym2 : StronglySymmetrical (hypAut (inducedHyp H (K.erase x)))
              (K.erase x \ B) := by
            rw [stronglySymmetrical_def]
            refine ⟨?_, fun a ha b hb hab ↦ strongTwins_iff.mpr ⟨hab, ?_⟩⟩
            · have : #(K.erase x \ B) = #A - 1 := by
                have h_eq : K.erase x \ B = A.erase x := by
                  ext z; simp [A, mem_erase, mem_sdiff]; tauto
                rw [h_eq, card_erase_of_mem hxA]
              have : 3 ≤ #A := by nlinarith
              omega
            · have haK' : a ∈ K.erase x := (mem_sdiff.mp ha).1
              have hbK' : b ∈ K.erase x := (mem_sdiff.mp hb).1
              have haA : a ∈ A := mem_sdiff.mpr ⟨mem_of_mem_erase haK', (mem_sdiff.mp ha).2⟩
              have hbA : b ∈ A := mem_sdiff.mpr ⟨mem_of_mem_erase hbK', (mem_sdiff.mp hb).2⟩
              exact swap_mem_hypAut_inducedHyp_mono (erase_subset x K) haK' hbK'
                (strongTwins_iff.mp ((stronglySymmetrical_def _).mp hSymB |>.2 a haA b hbA hab)).2
          have hinter_ne : ((K.erase x \ Sx x) ∩ (K.erase x \ B)).Nonempty := by
            have h_eq : (K.erase x \ Sx x) ∩ (K.erase x \ B) = K.erase x \ (Sx x ∪ B) := by
              ext z; simp only [mem_inter, mem_sdiff, mem_union]; tauto
            rw [h_eq, ← card_pos]
            have h1 : #(Sx x ∪ B) ≤ s + (t + 3) * s := by
              calc #(Sx x ∪ B) ≤ #(Sx x) + #B := card_union_le _ _
                _ ≤ s + (t + 3) * s := Nat.add_le_add hSx_card hBcard_le
            have h2 : s + (t + 3) * s < (t + 2) * (t + 3) * s := by
              have hs_pos : 1 ≤ s := by
                by_contra h0
                have hs0 : s = 0 := by omega
                subst hs0
                simp only [mul_zero] at hBcard_le
                omega
              nlinarith
            have h3 : #(K.erase x) = m := by rw [card_erase_of_mem hxK, hK]; omega
            have h4 := card_sdiff_add_card_inter (K.erase x) (Sx x ∪ B)
            have h5 : #(K.erase x ∩ (Sx x ∪ B)) ≤ #(Sx x ∪ B) := card_le_card inter_subset_right
            omega
          have hSymU12 := stronglySymmetrical_union hSym1 hSym2 hinter_ne
          -- Now `insert u (A.erase x) ⊆ (K.erase x \ Sx x) ∪ (K.erase x \ B)`.
          have hsub_union : insert u (A.erase x) ⊆ (K.erase x \ Sx x) ∪ (K.erase x \ B) := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hzA
            · exact mem_union_left _ (mem_sdiff.mpr
                ⟨mem_erase.mpr ⟨fun h ↦ hxB (h ▸ huB), hBK huB⟩, huSx⟩)
            · rw [mem_erase, mem_sdiff] at hzA
              exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzA.1, hzA.2.1⟩, hzA.2.2⟩)
          rw [stronglySymmetrical_def] at hSymU12 ⊢
          refine ⟨?_, fun a ha b hb hab ↦ hSymU12.2 a (hsub_union ha) b (hsub_union hb) hab⟩
          have : 3 ≤ #A := by nlinarith
          have : #(A.erase x) = #A - 1 := card_erase_of_mem hxA
          have : #(A.erase x) ≤ #(insert u (A.erase x)) := card_le_card (subset_insert _ _)
          omega
        -- Apply `lem_stepsym` to `inducedHyp H K`.
        obtain ⟨v, hvB, hSym_v⟩ := lem_stepsym
          (H := inducedHyp H K)
          (fun E hE ↦ hunif E (mem_inducedHyp.mp hE).1)
          (fun E hE ↦ by rw [hAB_union]; exact (mem_inducedHyp.mp hE).2)
          hAB_disj hAcard hSymB haug
        -- Contradict minimality of `B` using `B.erase v`.
        have hBv_eq : K \ B.erase v = insert v A := by
          ext z
          simp only [A, mem_sdiff, mem_erase, mem_insert]
          constructor
          · rintro ⟨hzK, hnot⟩
            by_cases hzv : z = v
            · exact Or.inl hzv
            · exact Or.inr ⟨hzK, fun hzB ↦ hnot ⟨hzv, hzB⟩⟩
          · rintro (rfl | ⟨hzK, hzB⟩)
            · exact ⟨hBK hvB, fun h ↦ h.1 rfl⟩
            · exact ⟨hzK, fun h ↦ hzB h.2⟩
        have hBv_cand : B.erase v ∈ cands := by
          rw [mem_filter, mem_powerset, hBv_eq]
          exact ⟨(erase_subset v B).trans hBU, hSym_v⟩
        have hle := hB_min (B.erase v) hBv_cand
        rw [card_erase_of_mem hvB] at hle
        omega
  obtain ⟨S, -, hSs, hSym⟩ := hCk (Fintype.card V) hcard le_rfl Finset.univ (card_univ)
  refine ⟨S, hSs, ?_⟩
  rw [inducedHyp_univ, ← compl_eq_univ_sdiff] at hSym
  exact hSym

/-- Corollary of `lem_local_to_global` phrased in terms of `IsDefectSet`: under the same local
symmetry-defect hypothesis, `H` admits a defect set `S` of size at most `s`. -/
theorem lem_local_to_global_defect [Fintype V] {s t : ℕ} (ht : 2 ≤ t)
    {H : Finset (Finset V)} (hunif : ∀ E ∈ H, #E = t)
    (hcard : max (t + 3) ((t + 2) * (t + 3) * s) ≤ Fintype.card V)
    (hloc : ∀ L : Finset V, #L = max (t + 3) ((t + 2) * (t + 3) * s) →
      ∃ S ⊆ L, #S ≤ s ∧ WeaklySymmetrical (hypAut (inducedHyp H L)) (L \ S)) :
    ∃ S : Finset V, #S ≤ s ∧ IsDefectSet (hypAut H) S := by
  have hloc' : ∀ L : Finset V, #L = max (t + 3) ((t + 2) * (t + 3) * s) →
      ∃ S ⊆ L, #S ≤ s ∧ StronglySymmetrical (hypAut (inducedHyp H L)) (L \ S) := by
    intro L hL
    obtain ⟨S, hSL, hSs, hW⟩ := hloc L hL
    rw [weaklySymmetrical_def] at hW
    exact ⟨S, hSL, hSs, (stronglySymmetrical_def _).mpr
      ⟨hW.1, fun x hx y hy hxy ↦ prop_weak_is_strong (hW.2 x hx y hy hxy)⟩⟩
  obtain ⟨S, hSs, hS⟩ := lem_local_to_global ht hunif hcard hloc'
  rw [stronglySymmetrical_def] at hS
  exact ⟨S, hSs, (isDefectSet_def S).mpr <| (weaklySymmetrical_def _).mpr
    ⟨hS.1, fun x hx y hy hxy ↦
      weakTwins_iff.mpr ⟨hxy, Or.inl (strongTwins_iff.mp (hS.2 x hx y hy hxy)).2⟩⟩⟩

end Papers.arxiv_1512_03547
