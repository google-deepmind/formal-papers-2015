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

public import Papers.arxiv_1512_03547.Twins
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Section 2.5: Classical Coherent Configurations

Section 2.5 (`main.tex:1238–1761`) of Babai, *Graph Isomorphism in Quasipolynomial Time*:
vertex-color awareness (`obs:vx-color`), degree awareness (`obs:deg-aware`), induced
subconfigurations, connected components of bipartite and homogeneous constituents
(`prop:CCbipartite`, `prop:CChomog`), contracting components (`lem:comp-neighborhood`,
`lem:comp-otherside`, `lem:comp-otherside2`, `cor:contract`), and strong/weak twin
characterizations, awareness, and equipartition (`obs:weakstrong`, `st-char`, `cor:st-aware`,
`cor:st-equi`, `lem:wt-char`, `cor:wt-aware`, `cor:wt-equi`).

## Main declarations

- `ClassicalCC`: a classical coherent configuration `(Ω; c, inv, p)` on a finite vertex set `Ω`.
- `ClassicalCC.obs_vx_color_left`, `ClassicalCC.obs_vx_color_right`: Observation `obs:vx-color`.
- `ClassicalCC.obs_deg_aware_out`, `ClassicalCC.obs_deg_aware_in`: Observation `obs:deg-aware`.
- `ClassicalCC.induce`: Proposition (induced subconfiguration on a union of vertex-color classes).
- `ClassicalCC.prop_CChomog`, `ClassicalCC.prop_CCbipartite`: Propositions `prop:CChomog` and
  `prop:CCbipartite`.
- `ClassicalCC.lem_comp_neighborhood`, `ClassicalCC.lem_comp_otherside`,
  `ClassicalCC.lem_comp_otherside2`: Lemmas `lem:comp-neighborhood`, `lem:comp-otherside`,
  `lem:comp-otherside2`, and Corollary `cor:contract`.
- `ClassicalCC.obs_weakstrong`, `ClassicalCC.lem_st_char`, `ClassicalCC.cor_st_aware`,
  `ClassicalCC.cor_st_equi`, `ClassicalCC.lem_wt_char`, `ClassicalCC.cor_wt_aware`,
  `ClassicalCC.cor_wt_equi`.
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

/-- A *classical coherent configuration* on a finite vertex set `Ω` with color set `ι`
(Section 2.5.1). `color x y` is the color `c(x, y)` of the pair `(x, y)`, `vcolor x = color x x`
is the vertex color `c(x)`, `inv i` is the transpose color `i⁻`, and `p i j k` are the
intersection numbers `p(i, j, k)`. -/
structure ClassicalCC (Ω ι : Type*) [Fintype Ω] [DecidableEq Ω] [DecidableEq ι] where
  /-- Pair coloring `c : Ω × Ω → ι`. -/
  color : Ω → Ω → ι
  /-- Transpose color map `i ↦ i⁻`. -/
  inv : ι → ι
  /-- Structure constants `p(i, j, k) = |{z | c(x, z) = i ∧ c(z, y) = j}|` for `c(x, y) = k`. -/
  p : ι → ι → ι → ℕ
  /-- Every color is realized by at least one ordered pair. -/
  surj : ∀ i : ι, ∃ x y : Ω, color x y = i
  /-- Diagonal colors are disjoint from off-diagonal colors. -/
  diag_sep : ∀ x y z : Ω, color x x = color y z → y = z
  /-- Transpose closure: `c(y, x) = c(x, y)⁻`. -/
  color_swap : ∀ x y : Ω, color y x = inv (color x y)
  /-- Coherence condition. -/
  coherent : ∀ (x y : Ω) (i j : ι),
    #(univ.filter fun z : Ω ↦ color x z = i ∧ color z y = j) = p i j (color x y)

namespace ClassicalCC

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι] (X : ClassicalCC Ω ι)

/-- The vertex color `c(x) = c(x, x)`. -/
def vcolor (x : Ω) : ι := X.color x x

theorem vcolor_def (x : Ω) : X.vcolor x = X.color x x := by rfl

/-- The vertex-color class of color `l`. -/
def vcolorClass (l : ι) : Finset Ω := univ.filter fun x ↦ X.vcolor x = l

theorem mem_vcolorClass {l : ι} {x : Ω} : x ∈ X.vcolorClass l ↔ X.vcolor x = l := by
  simp [vcolorClass]

/-- The out-degree of `x` in constituent `i`. -/
def outDeg (i : ι) (x : Ω) : ℕ := #(univ.filter fun z : Ω ↦ X.color x z = i)

theorem outDeg_def (i : ι) (x : Ω) :
    X.outDeg i x = #(univ.filter fun z : Ω ↦ X.color x z = i) := by rfl

/-- The in-degree of `y` in constituent `i`. -/
def inDeg (i : ι) (y : Ω) : ℕ := #(univ.filter fun z : Ω ↦ X.color z y = i)

theorem inDeg_def (i : ι) (y : Ω) :
    X.inDeg i y = #(univ.filter fun z : Ω ↦ X.color z y = i) := by rfl

/-- The automorphism group of `X` as a binary relational structure. -/
def ccAut : Subgroup (Perm Ω) :=
  relAut fun i : ι ↦ {w : Fin 2 → Ω | X.color (w 0) (w 1) = i}

theorem mem_ccAut {σ : Perm Ω} :
    σ ∈ X.ccAut ↔ ∀ x y : Ω, X.color (σ x) (σ y) = X.color x y := by
  rw [ccAut, mem_relAut]
  constructor
  · intro h x y
    exact (h (X.color x y) ![x, y]).mpr rfl
  · intro h i w
    change X.color (σ (w 0)) (σ (w 1)) = i ↔ X.color (w 0) (w 1) = i
    rw [h]

private lemma finite_color {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (X : ClassicalCC Ω ι) : Finite ι :=
  Finite.of_surjective (fun p : Ω × Ω ↦ X.color p.1 p.2) fun i ↦ by
    obtain ⟨x, y, h⟩ := X.surj i
    exact ⟨(x, y), h⟩

theorem inv_inv (i : ι) : X.inv (X.inv i) = i := by
  obtain ⟨x, y, hxy⟩ := X.surj i
  rw [← hxy, ← X.color_swap, ← X.color_swap]

theorem inv_vcolor (x : Ω) : X.inv (X.vcolor x) = X.vcolor x := by
  rw [vcolor, ← X.color_swap]

theorem p_vcolor_left (x y : Ω) : X.p (X.vcolor x) (X.color x y) (X.color x y) = 1 := by
  rw [← X.coherent x y (X.vcolor x) (X.color x y)]
  have hset : (univ.filter fun z : Ω ↦ X.color x z = X.vcolor x ∧ X.color z y = X.color x y) =
      {x} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, -⟩
      exact (X.diag_sep x x z h1.symm).symm
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [hset, card_singleton]

theorem p_vcolor_right (x y : Ω) : X.p (X.color x y) (X.vcolor y) (X.color x y) = 1 := by
  rw [← X.coherent x y (X.color x y) (X.vcolor y)]
  have hset : (univ.filter fun z : Ω ↦ X.color x z = X.color x y ∧ X.color z y = X.vcolor y) =
      {y} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, h2⟩
      exact X.diag_sep y z y h2.symm
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [hset, card_singleton]

/-- **Observation `obs:vx-color` (left).** All out-vertices of constituent `i` have the same
vertex color. -/
theorem obs_vx_color_left {x y x' y' : Ω} (h : X.color x y = X.color x' y') :
    X.vcolor x = X.vcolor x' := by
  have hp : X.p (X.vcolor x) (X.color x' y') (X.color x' y') = 1 := by
    rw [← h]
    exact X.p_vcolor_left x y
  rw [← X.coherent x' y' (X.vcolor x) (X.color x' y')] at hp
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #(univ.filter fun z : Ω ↦
    X.color x' z = X.vcolor x ∧ X.color z y' = X.color x' y') by omega)
  rcases (mem_filter.mp hz).right with ⟨h1, -⟩
  have hzx' : x' = z := X.diag_sep x x' z h1.symm
  rw [← h1, ← hzx', vcolor]

/-- **Observation `obs:vx-color` (right).** All in-vertices of constituent `i` have the same
vertex color. -/
theorem obs_vx_color_right {x y x' y' : Ω} (h : X.color x y = X.color x' y') :
    X.vcolor y = X.vcolor y' := by
  have h' : X.color y x = X.color y' x' := by
    rw [X.color_swap x y, X.color_swap x' y', h]
  exact X.obs_vx_color_left h'

theorem outDeg_eq_p (i : ι) (x : Ω) : X.outDeg i x = X.p i (X.inv i) (X.vcolor x) := by
  rw [outDeg, vcolor, ← X.coherent x x i (X.inv i)]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h, by rw [X.color_swap, h]⟩, fun ⟨h, _⟩ ↦ h⟩

theorem inDeg_eq_p (i : ι) (y : Ω) : X.inDeg i y = X.p (X.inv i) i (X.vcolor y) := by
  rw [inDeg, vcolor, ← X.coherent y y (X.inv i) i]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ ⟨by rw [X.color_swap, h], h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- **Observation `obs:deg-aware` (out-degree).** All out-vertices of constituent `i` have the
same out-degree in `i`. -/
theorem obs_deg_aware_out {i : ι} {x y x' y' : Ω}
    (h1 : X.color x y = i) (h2 : X.color x' y' = i) :
    X.outDeg i x = X.outDeg i x' := by
  rw [X.outDeg_eq_p, X.outDeg_eq_p, X.obs_vx_color_left (h1.trans h2.symm)]

/-- **Observation `obs:deg-aware` (in-degree).** All in-vertices of constituent `i` have the
same in-degree in `i`. -/
theorem obs_deg_aware_in {i : ι} {x y x' y' : Ω}
    (h1 : X.color x y = i) (h2 : X.color x' y' = i) :
    X.inDeg i y = X.inDeg i y' := by
  rw [X.inDeg_eq_p, X.inDeg_eq_p, X.obs_vx_color_right (h1.trans h2.symm)]

/-- Every vertex of the same vertex color as an out-vertex of `i` has an outgoing edge of color
`i`. -/
theorem exists_color_eq_of_vcolor_eq {x y u : Ω} (hv : X.vcolor u = X.vcolor x) :
    ∃ v : Ω, X.color u v = X.color x y := by
  have hpos : 0 < X.outDeg (X.color x y) u := by
    rw [X.outDeg_eq_p, hv, ← X.outDeg_eq_p, outDeg]
    exact card_pos.mpr ⟨y, by simp⟩
  obtain ⟨v, hv'⟩ := card_pos.mp hpos
  exact ⟨v, (mem_filter.mp hv').right⟩

/-! ### Induced subconfiguration on a union of vertex-color classes -/

/-- **Proposition (Induced subconfiguration).** Restricting a coherent configuration `X` to a
union `Δ` of vertex-color classes yields a coherent configuration. -/
def induce (Δ : Finset Ω) (hΔ : ∀ x ∈ Δ, ∀ y : Ω, X.vcolor y = X.vcolor x → y ∈ Δ) :
    ClassicalCC Δ {i : ι // ∃ a b : Δ, X.color a b = i} where
  color a b := ⟨X.color a b, a, b, rfl⟩
  inv i := ⟨X.inv i.val, by
    rcases i.prop with ⟨a, b, hab⟩
    exact ⟨b, a, by rw [X.color_swap, hab]⟩⟩
  p i j k := X.p i.val j.val k.val
  surj i := by
    rcases i.prop with ⟨a, b, hab⟩
    exact ⟨a, b, Subtype.ext hab⟩
  diag_sep a b c h := by
    have hval : X.color a a = X.color b c := congrArg Subtype.val h
    exact Subtype.ext (X.diag_sep a b c hval)
  color_swap a b := Subtype.ext (X.color_swap a b)
  coherent a b i j := by
    rw [← X.coherent a b i.val j.val]
    refine card_bij (fun (z : Δ) _ ↦ (z : Ω)) ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ heq
      exact Subtype.ext heq
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      rcases i.prop with ⟨a₀, b₀, hab₀⟩
      have hv : X.vcolor z = X.vcolor b₀ := X.obs_vx_color_right (hz.left.trans hab₀.symm)
      have hzΔ : z ∈ Δ := hΔ b₀ b₀.prop z hv
      refine ⟨⟨z, hzΔ⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff]
      exact hz

theorem induce_color_val (Δ : Finset Ω)
    (hΔ : ∀ x ∈ Δ, ∀ y : Ω, X.vcolor y = X.vcolor x → y ∈ Δ) (a b : Δ) :
    ((X.induce Δ hΔ).color a b).val = X.color a.1 b.1 := by rfl

theorem induce_vcolor_val (Δ : Finset Ω)
    (hΔ : ∀ x ∈ Δ, ∀ y : Ω, X.vcolor y = X.vcolor x → y ∈ Δ) (a : Δ) :
    ((X.induce Δ hΔ).vcolor a).val = X.vcolor a.1 := by rfl

/-! ### Walk counts and connected components of constituents -/

/-- Number of directed walks of length `k` from `x` to `y` using edges in `S : Finset ι`. -/
def walkCount (S : Finset ι) : ℕ → Ω → Ω → ℕ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z : Ω, (if X.color x z ∈ S then 1 else 0) * walkCount S k z y

private lemma walkCount_eq_of_color_eq (S : Finset ι) :
    ∀ (k : ℕ) {x y x' y' : Ω}, X.color x y = X.color x' y' →
      X.walkCount S k x y = X.walkCount S k x' y'
  | 0, x, y, x', y', h => by
    simp only [walkCount]
    have hiff : x = y ↔ x' = y' := by
      constructor
      · rintro rfl; exact X.diag_sep x x' y' h
      · rintro rfl; exact X.diag_sep x' x y h.symm
    by_cases hxy : x = y
    · simp [hxy, hiff.mp hxy]
    · simp [hxy, mt hiff.mpr hxy]
  | k + 1, x, y, x', y', h => by
    have : Finite ι := finite_color X
    let : Fintype ι := Fintype.ofFinite ι
    simp only [walkCount]
    have hsplit : ∀ (u v : Ω),
        ∑ z : Ω, (if X.color u z ∈ S then 1 else 0) * X.walkCount S k z v =
          ∑ i ∈ S, ∑ j : ι, ∑ z ∈ univ.filter (fun z ↦ X.color u z = i ∧ X.color z v = j),
            X.walkCount S k z v := by
      intro u v
      have h1 : ∀ z : Ω, (if X.color u z ∈ S then 1 else 0) * X.walkCount S k z v =
          ∑ i ∈ S, ∑ j : ι,
            if X.color u z = i ∧ X.color z v = j then X.walkCount S k z v else 0 := by
        intro z
        by_cases hS : X.color u z ∈ S
        · simp only [hS, ↓reduceIte, one_mul]
          rw [sum_eq_single (X.color u z) (fun i _ hi ↦ sum_eq_zero fun j _ ↦ by
            simp [Ne.symm hi]) (fun hnot ↦ absurd hS hnot)]
          rw [sum_eq_single (X.color z v) (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun hnot ↦ absurd (mem_univ _) hnot)]
          simp
        · simp only [hS, ↓reduceIte, zero_mul]
          refine (sum_eq_zero fun i hi ↦ sum_eq_zero fun j _ ↦ ?_).symm
          have hne : X.color u z ≠ i := fun heq ↦ hS (heq ▸ hi)
          simp [hne]
      calc ∑ z : Ω, (if X.color u z ∈ S then 1 else 0) * X.walkCount S k z v
          = ∑ z : Ω, ∑ i ∈ S, ∑ j : ι,
              if X.color u z = i ∧ X.color z v = j then X.walkCount S k z v else 0 :=
            sum_congr rfl fun z _ ↦ h1 z
        _ = ∑ i ∈ S, ∑ z : Ω, ∑ j : ι,
              if X.color u z = i ∧ X.color z v = j then X.walkCount S k z v else 0 := sum_comm
        _ = ∑ i ∈ S, ∑ j : ι, ∑ z : Ω,
              if X.color u z = i ∧ X.color z v = j then X.walkCount S k z v else 0 :=
            sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ i ∈ S, ∑ j : ι, ∑ z ∈ univ.filter (fun z ↦ X.color u z = i ∧ X.color z v = j),
              X.walkCount S k z v :=
            sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ (sum_filter _ _).symm
    rw [hsplit x y, hsplit x' y']
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    obtain ⟨u₀, v₀, huv₀⟩ := X.surj j
    have hconst : ∀ (u v : Ω),
        ∑ z ∈ univ.filter (fun z ↦ X.color u z = i ∧ X.color z v = j), X.walkCount S k z v =
          X.p i j (X.color u v) * X.walkCount S k u₀ v₀ := by
      intro u v
      have hcongr : ∑ z ∈ univ.filter (fun z ↦ X.color u z = i ∧ X.color z v = j),
          X.walkCount S k z v =
          ∑ _z ∈ univ.filter (fun z ↦ X.color u z = i ∧ X.color z v = j),
            X.walkCount S k u₀ v₀ :=
        sum_congr rfl fun z hz ↦
          walkCount_eq_of_color_eq S k ((mem_filter.mp hz).right.right.trans huv₀.symm)
      rw [hcongr, sum_const, smul_eq_mul, X.coherent u v i j]
    rw [hconst x y, hconst x' y', h]

private lemma exists_walkCount_pos_iff_reflTransGen (S : Finset ι) (x y : Ω) :
    (∃ k : ℕ, 0 < X.walkCount S k x y) ↔
      Relation.ReflTransGen (fun u v ↦ X.color u v ∈ S) x y := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing x with
    | zero =>
      simp only [walkCount] at hk
      split_ifs at hk with hxy
      · subst hxy; exact Relation.ReflTransGen.refl
      · omega
    | succ k ih =>
      simp only [walkCount] at hk
      obtain ⟨z, -, hzpos⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      split_ifs at hzpos with hxz
      · exact Relation.ReflTransGen.head hxz (ih z (Nat.pos_of_ne_zero (by simpa using hzpos)))
      · simp at hzpos
  · intro h
    induction h with
    | refl => exact ⟨0, by simp [walkCount]⟩
    | @tail b c _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      have htail : ∀ (m : ℕ) {a : Ω}, 0 < X.walkCount S m a b →
          0 < X.walkCount S (m + 1) a c := by
        intro m
        induction m with
        | zero =>
          intro a ha
          simp only [walkCount] at ha ⊢
          split_ifs at ha with hab
          · subst hab
            refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨c, mem_univ c, ?_⟩
            simp [hstep]
          · omega
        | succ m ihm =>
          intro a ha
          simp only [walkCount] at ha ⊢
          obtain ⟨z, -, hzpos⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp ha)
          split_ifs at hzpos with haz
          · refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨z, mem_univ z, ?_⟩
            simp only [haz, ↓reduceIte, one_mul]
            exact ihm (Nat.pos_of_ne_zero (by simpa using hzpos))
          · simp at hzpos
      exact ⟨k + 1, htail k hk⟩

/-- Directed reachability along edges in `S` depends only on the pair color `c(x, y)`. -/
theorem reflTransGen_iff_of_color_eq (S : Finset ι) {x y x' y' : Ω}
    (h : X.color x y = X.color x' y') :
    Relation.ReflTransGen (fun u v ↦ X.color u v ∈ S) x y ↔
      Relation.ReflTransGen (fun u v ↦ X.color u v ∈ S) x' y' := by
  rw [← X.exists_walkCount_pos_iff_reflTransGen, ← X.exists_walkCount_pos_iff_reflTransGen]
  exact exists_congr fun k ↦ by rw [X.walkCount_eq_of_color_eq S k h]

/-- Weak reachability in constituent `i`: reachability along `{i, i⁻}`. -/
def WeakReach (i : ι) (x y : Ω) : Prop :=
  Relation.ReflTransGen (fun u v ↦ X.color u v ∈ ({i, X.inv i} : Finset ι)) x y

/-- Strong (directed) reachability in constituent `i`. -/
def StrongReach (i : ι) (x y : Ω) : Prop :=
  Relation.ReflTransGen (fun u v ↦ X.color u v = i) x y

theorem weakReach_refl (i : ι) (x : Ω) : X.WeakReach i x x :=
  Relation.ReflTransGen.refl

theorem weakReach_def (i : ι) (x y : Ω) :
    X.WeakReach i x y ↔
      Relation.ReflTransGen (fun u v ↦ X.color u v ∈ ({i, X.inv i} : Finset ι)) x y := Iff.rfl

theorem weakReach_single (i : ι) {x y : Ω} (h : X.color x y = i) : X.WeakReach i x y :=
  Relation.ReflTransGen.single (by simp [h])

theorem weakReach_trans (i : ι) {x y z : Ω} (h1 : X.WeakReach i x y) (h2 : X.WeakReach i y z) :
    X.WeakReach i x z :=
  Relation.ReflTransGen.trans h1 h2

theorem weakReach_symm (i : ι) {x y : Ω} (h : X.WeakReach i x y) : X.WeakReach i y x := by
  unfold WeakReach at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    have hrev : X.color c b ∈ ({i, X.inv i} : Finset ι) := by
      simp only [mem_insert, mem_singleton] at hstep ⊢
      rw [X.color_swap]
      rcases hstep with h1 | h2
      · exact Or.inr (congrArg X.inv h1)
      · exact Or.inl (by rw [h2, X.inv_inv])
    exact Relation.ReflTransGen.head hrev ih

theorem weakReach_iff_of_color_eq (i : ι) {x y x' y' : Ω}
    (h : X.color x y = X.color x' y') : X.WeakReach i x y ↔ X.WeakReach i x' y' :=
  X.reflTransGen_iff_of_color_eq {i, X.inv i} h

theorem strongReach_iff_of_color_eq (i : ι) {x y x' y' : Ω}
    (h : X.color x y = X.color x' y') : X.StrongReach i x y ↔ X.StrongReach i x' y' := by
  have h1 : ∀ u v, X.color u v = i ↔ X.color u v ∈ ({i} : Finset ι) := fun _ _ ↦ by simp
  simp only [StrongReach, h1]
  exact X.reflTransGen_iff_of_color_eq {i} h

/-- Universal equipartition lemma: for any color-invariant relation `R : Ω → Ω → Prop`, the
number of `y` with `R x y` depends only on the vertex color `X.vcolor x`. -/
theorem ncard_setOf_eq_of_vcolor_eq (R : Ω → Ω → Prop)
    (hinv : ∀ x y x' y', X.color x y = X.color x' y' → (R x y ↔ R x' y'))
    {x x' : Ω} (hv : X.vcolor x = X.vcolor x') :
    {y : Ω | R x y}.ncard = {y : Ω | R x' y}.ncard := by
  classical
  have : Finite ι := finite_color X
  let : Fintype ι := Fintype.ofFinite ι
  have hsum : ∀ u : Ω, {y : Ω | R u y}.ncard =
      ∑ j ∈ univ.filter (fun j : ι ↦ ∃ a b, X.color a b = j ∧ R a b),
        X.p j (X.inv j) (X.vcolor u) := by
    intro u
    have hcoe : {y : Ω | R u y}.ncard = #(univ.filter fun y : Ω ↦ R u y) := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp
    rw [hcoe]
    calc #(univ.filter fun y : Ω ↦ R u y)
        = #(univ.biUnion fun j : ι ↦ univ.filter fun y : Ω ↦ R u y ∧ X.color u y = j) := by
            congr 1
            ext y
            simp
      _ = ∑ j : ι, #(univ.filter fun y : Ω ↦ R u y ∧ X.color u y = j) := by
            refine card_biUnion fun j₁ _ j₂ _ hne ↦ ?_
            dsimp only [Function.onFun]
            rw [disjoint_left]
            intro y hy₁ hy₂
            exact hne
              ((mem_filter.mp hy₁).right.right.symm.trans (mem_filter.mp hy₂).right.right)
      _ = ∑ j ∈ univ.filter (fun j : ι ↦ ∃ a b, X.color a b = j ∧ R a b),
            X.p j (X.inv j) (X.vcolor u) := by
            rw [sum_filter]
            refine sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · obtain ⟨a, b, hab, hRab⟩ := hj
              have hset : (univ.filter fun y : Ω ↦ R u y ∧ X.color u y = j) =
                  univ.filter fun y : Ω ↦ X.color u y = j := by
                ext y
                simp only [mem_filter, mem_univ, true_and]
                exact ⟨fun ⟨_, h⟩ ↦ h, fun hy ↦ ⟨(hinv u y a b (hy.trans hab.symm)).mpr hRab, hy⟩⟩
              rw [hset]
              exact X.outDeg_eq_p j u
            · push Not at hj
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro y hy
              rcases (mem_filter.mp hy).right with ⟨hRuy, hcuy⟩
              exact hj u y hcuy hRuy
  rw [hsum x, hsum x', hv]

/-- **Proposition `prop:CChomog` (Homogeneous connected components).** If `X_i` is a homogeneous
constituent in vertex-color class `l`, then:
1. every weakly connected component of `X_i` in `C_l` is strongly connected (`WeakReach i x y ↔
   StrongReach i x y`), and
2. all connected components of `X_i` in `C_l` have the same size. -/
theorem prop_CChomog {i l : ι}
    (hhom : ∀ u v : Ω, X.color u v = i → X.vcolor u = l ∧ X.vcolor v = l) :
    (∀ x y : Ω, X.vcolor x = l → (X.WeakReach i x y ↔ X.StrongReach i x y)) ∧
      (∀ x x' : Ω, X.vcolor x = l → X.vcolor x' = l →
        {y : Ω | X.WeakReach i x y}.ncard = {y : Ω | X.WeakReach i x' y}.ncard) := by
  classical
  have hstrong_symm : ∀ x y : Ω, X.vcolor x = l → X.StrongReach i x y → X.StrongReach i y x := by
    intro x y hxl hxy
    have hyl : X.vcolor y = l := by
      induction hxy with
      | refl => exact hxl
      | tail _ hstep _ => exact (hhom _ _ hstep).right
    have hsub : {z : Ω | X.StrongReach i y z} ⊆ {z : Ω | X.StrongReach i x z} :=
      fun _ hz ↦ Relation.ReflTransGen.trans hxy hz
    have hcard : {z : Ω | X.StrongReach i x z}.ncard = {z : Ω | X.StrongReach i y z}.ncard :=
      X.ncard_setOf_eq_of_vcolor_eq (X.StrongReach i)
        (fun _ _ _ _ h ↦ X.strongReach_iff_of_color_eq i h) (hxl.trans hyl.symm)
    have heq : {z : Ω | X.StrongReach i y z} = {z : Ω | X.StrongReach i x z} :=
      Set.eq_of_subset_of_ncard_le hsub hcard.le (Set.toFinite _)
    have hxmem : x ∈ {z : Ω | X.StrongReach i y z} := by
      rw [heq]
      exact Relation.ReflTransGen.refl
    exact hxmem
  refine ⟨fun x y hxl ↦ ⟨fun hw ↦ ?_, fun hs ↦ ?_⟩, fun x x' hxl hx'l ↦ ?_⟩
  · unfold WeakReach at hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      simp only [mem_insert, mem_singleton] at hstep
      rcases hstep with hbc | hcb
      · exact Relation.ReflTransGen.tail ih hbc
      · have hcb' : X.color c b = i := by rw [X.color_swap b c, hcb, X.inv_inv]
        have hcl : X.vcolor c = l := (hhom c b hcb').left
        have hbc_str : X.StrongReach i b c :=
          hstrong_symm c b hcl (Relation.ReflTransGen.single hcb')
        exact Relation.ReflTransGen.trans ih hbc_str
  · unfold StrongReach at hs
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih (by simp [hstep])
  · exact X.ncard_setOf_eq_of_vcolor_eq (X.WeakReach i)
      (fun _ _ _ _ h ↦ X.weakReach_iff_of_color_eq i h) (hxl.trans hx'l.symm)

/-- **Proposition `prop:CCbipartite` (Bipartite connected components).** If `X_i` is a constituent
between vertex-color classes `l₁` and `l₂`, then:
1. `X_i` is semiregular (all vertices in `C_{l₁}` have the same out-degree in `i`, and all
   vertices in `C_{l₂}` have the same in-degree in `i`), and
2. the weakly connected components of `X_i` equipartition both `C_{l₁}` and `C_{l₂}`. -/
theorem prop_CCbipartite {i l₁ l₂ : ι} :
    (∀ x x' : Ω, X.vcolor x = l₁ → X.vcolor x' = l₁ → X.outDeg i x = X.outDeg i x') ∧
      (∀ y y' : Ω, X.vcolor y = l₂ → X.vcolor y' = l₂ → X.inDeg i y = X.inDeg i y') ∧
      (∀ x x' : Ω, X.vcolor x = l₁ → X.vcolor x' = l₁ →
        {z : Ω | X.WeakReach i x z ∧ X.vcolor z = l₁}.ncard =
          {z : Ω | X.WeakReach i x' z ∧ X.vcolor z = l₁}.ncard) ∧
      (∀ y y' : Ω, X.vcolor y = l₂ → X.vcolor y' = l₂ →
        {z : Ω | X.WeakReach i y z ∧ X.vcolor z = l₂}.ncard =
          {z : Ω | X.WeakReach i y' z ∧ X.vcolor z = l₂}.ncard) := by
  refine ⟨fun x x' hx hx' ↦ by rw [X.outDeg_eq_p, X.outDeg_eq_p, hx, hx'],
    fun y y' hy hy' ↦ by rw [X.inDeg_eq_p, X.inDeg_eq_p, hy, hy'], ?_, ?_⟩
  · intro x x' hx hx'
    exact X.ncard_setOf_eq_of_vcolor_eq (fun a b ↦ X.WeakReach i a b ∧ X.vcolor b = l₁)
      (fun a b a' b' h ↦ by
        rw [X.weakReach_iff_of_color_eq i h, X.obs_vx_color_right h]) (hx.trans hx'.symm)
  · intro y y' hy hy'
    exact X.ncard_setOf_eq_of_vcolor_eq (fun a b ↦ X.WeakReach i a b ∧ X.vcolor b = l₂)
      (fun a b a' b' h ↦ by
        rw [X.weakReach_iff_of_color_eq i h, X.obs_vx_color_right h]) (hy.trans hy'.symm)

/-! ### Contracting components (`lem:comp-neighborhood` – `cor:contract`) -/

/-- **Lemma `lem:comp-neighborhood`.** Let `X_{i₃}` be a constituent in `C_{l₁}` and `X_{i₄}` a
constituent from `C_{l₁}` to `C_{l₂}`. For each component `B(x)` of `X_{i₃}` (`x ∈ C_{l₁}`), the
size of its `i₄`-neighborhood `{v ∈ C_{l₂} | ∃ w ∈ B(x), c(w, v) = i₄}` does not depend on
`x ∈ C_{l₁}`. -/
theorem lem_comp_neighborhood {i₃ i₄ l₁ l₂ : ι}
    {x x' : Ω} (hx : X.vcolor x = l₁) (hx' : X.vcolor x' = l₁) :
    {v : Ω | X.vcolor v = l₂ ∧ ∃ w : Ω, X.WeakReach i₃ x w ∧ X.color w v = i₄}.ncard =
      {v : Ω | X.vcolor v = l₂ ∧ ∃ w : Ω, X.WeakReach i₃ x' w ∧ X.color w v = i₄}.ncard := by
  refine X.ncard_setOf_eq_of_vcolor_eq
    (fun a b ↦ X.vcolor b = l₂ ∧ ∃ w : Ω, X.WeakReach i₃ a w ∧ X.color w b = i₄)
    (fun a b a' b' h ↦ ?_) (hx.trans hx'.symm)
  refine and_congr (by rw [X.obs_vx_color_right h]) ?_
  have hiff : ∀ u v : Ω, (∃ w : Ω, X.WeakReach i₃ u w ∧ X.color w v = i₄) ↔
      ∃ j : ι, 0 < X.p j i₄ (X.color u v) ∧ ∃ r s : Ω, X.color r s = j ∧ X.WeakReach i₃ r s := by
    intro u v
    constructor
    · rintro ⟨w, hwu, hwv⟩
      refine ⟨X.color u w, ?_, u, w, rfl, hwu⟩
      rw [← X.coherent u v (X.color u w) i₄]
      exact card_pos.mpr ⟨w, by simp [hwv]⟩
    · rintro ⟨j, hjpos, r, s, hrs, hWrs⟩
      rw [← X.coherent u v j i₄] at hjpos
      obtain ⟨w, hw⟩ := card_pos.mp hjpos
      rcases (mem_filter.mp hw).right with ⟨huw, hwv⟩
      exact ⟨w, (X.weakReach_iff_of_color_eq i₃ (huw.trans hrs.symm)).mpr hWrs, hwv⟩
  rw [hiff a b, hiff a' b', h]

/-- **Lemma `lem:comp-otherside`.** For `x, x' ∈ C_{l₁}` and `y, y' ∈ C_{l₂}` with
`c(x, y) = c(x', y') = i₄`, the number of vertices `z` in `B(x)` with `c(z, y) = i₄` does not
depend on the choice of `(x, y)`. -/
theorem lem_comp_otherside {i₃ i₄ : ι}
    {x y x' y' : Ω} (hxy : X.color x y = i₄) (hx'y' : X.color x' y' = i₄) :
    {z : Ω | X.WeakReach i₃ x z ∧ X.color z y = i₄}.ncard =
      {z : Ω | X.WeakReach i₃ x' z ∧ X.color z y' = i₄}.ncard := by
  classical
  have : Finite ι := finite_color X
  let : Fintype ι := Fintype.ofFinite ι
  have hsum : ∀ u v : Ω, X.color u v = i₄ →
      {z : Ω | X.WeakReach i₃ u z ∧ X.color z v = i₄}.ncard =
        ∑ j ∈ univ.filter (fun j : ι ↦ ∃ r s : Ω, X.color r s = j ∧ X.WeakReach i₃ r s),
          X.p j i₄ i₄ := by
    intro u v huv
    have hcoe : {z : Ω | X.WeakReach i₃ u z ∧ X.color z v = i₄}.ncard =
        #(univ.filter fun z : Ω ↦ X.WeakReach i₃ u z ∧ X.color z v = i₄) := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext z
      simp
    rw [hcoe]
    calc #(univ.filter fun z : Ω ↦ X.WeakReach i₃ u z ∧ X.color z v = i₄)
        = #(univ.biUnion fun j : ι ↦
              univ.filter fun z : Ω ↦ X.WeakReach i₃ u z ∧ X.color u z = j ∧ X.color z v = i₄) := by
            congr 1
            ext z
            simp
      _ = ∑ j : ι,
            #(univ.filter fun z : Ω ↦ X.WeakReach i₃ u z ∧ X.color u z = j ∧ X.color z v = i₄) := by
            refine card_biUnion fun j₁ _ j₂ _ hne ↦ ?_
            dsimp only [Function.onFun]
            rw [disjoint_left]
            intro z hz₁ hz₂
            exact hne
              ((mem_filter.mp hz₁).right.right.left.symm.trans
                (mem_filter.mp hz₂).right.right.left)
      _ = ∑ j ∈ univ.filter (fun j : ι ↦ ∃ r s : Ω, X.color r s = j ∧ X.WeakReach i₃ r s),
            X.p j i₄ i₄ := by
            rw [sum_filter]
            refine sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · obtain ⟨r, s, hrs, hWrs⟩ := hj
              have hset : (univ.filter fun z : Ω ↦
                    X.WeakReach i₃ u z ∧ X.color u z = j ∧ X.color z v = i₄) =
                  univ.filter fun z : Ω ↦ X.color u z = j ∧ X.color z v = i₄ := by
                ext z
                simp only [mem_filter, mem_univ, true_and]
                exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨huz, hzv⟩ ↦
                  ⟨(X.weakReach_iff_of_color_eq i₃ (huz.trans hrs.symm)).mpr hWrs, huz, hzv⟩⟩
              rw [hset]
              exact (X.coherent u v j i₄).trans (by rw [huv])
            · push Not at hj
              rw [card_eq_zero, eq_empty_iff_forall_notMem]
              intro z hz
              rcases (mem_filter.mp hz).right with ⟨hW, huz, -⟩
              exact hj u z huz hW
  rw [hsum x y hxy, hsum x' y' hx'y']

/-- **Lemma `lem:comp-otherside2` & Corollary `cor:contract` (Contracting components).**
For any `y, y' ∈ C_{l₂}` (both in-vertices of `i₄`), the number of connected components `B` of
`X_{i₃}` containing a vertex `x` with `c(x, y) = i₄` is independent of `y`. Together with
`lem_comp_neighborhood`, the contracted bipartite graph between `C_{l₂}` and the components of
`X_{i₃}` is semiregular. -/
theorem lem_comp_otherside2 {i₃ i₄ l₂ : ι}
    {x₀ y₀ : Ω} (h₀ : X.color x₀ y₀ = i₄)
    {y y' : Ω} (hy : X.vcolor y = l₂) (hy' : X.vcolor y' = l₂) :
    {B : Set Ω | (∃ z : Ω, B = {w : Ω | X.WeakReach i₃ z w}) ∧
        ∃ x ∈ B, X.color x y = i₄}.ncard =
      {B : Set Ω | (∃ z : Ω, B = {w : Ω | X.WeakReach i₃ z w}) ∧
        ∃ x ∈ B, X.color x y' = i₄}.ncard := by
  classical
  set q := {z : Ω | X.WeakReach i₃ x₀ z ∧ X.color z y₀ = i₄}.ncard
  have hqpos : 0 < q :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, X.weakReach_refl i₃ x₀, h₀⟩
  have hcount : ∀ v : Ω,
      {B : Set Ω | (∃ z : Ω, B = {w : Ω | X.WeakReach i₃ z w}) ∧
          ∃ x ∈ B, X.color x v = i₄}.ncard * q = X.inDeg i₄ v := by
    intro v
    set comps : Finset (Finset Ω) :=
      (univ.image fun z : Ω ↦ univ.filter fun w : Ω ↦ X.WeakReach i₃ z w).filter
        fun B ↦ ∃ x ∈ B, X.color x v = i₄
    have hbij : {B : Set Ω | (∃ z : Ω, B = {w : Ω | X.WeakReach i₃ z w}) ∧
        ∃ x ∈ B, X.color x v = i₄}.ncard = #comps := by
      have himg : {B : Set Ω | (∃ z : Ω, B = {w : Ω | X.WeakReach i₃ z w}) ∧
          ∃ x ∈ B, X.color x v = i₄} =
          (fun B : Finset Ω ↦ (B : Set Ω)) '' (comps : Set (Finset Ω)) := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, comps, mem_filter, mem_image,
          mem_univ, true_and]
        constructor
        · rintro ⟨⟨z, rfl⟩, x, hzx, hxv⟩
          refine ⟨univ.filter fun w : Ω ↦ X.WeakReach i₃ z w, ⟨⟨z, rfl⟩, x, ?_, hxv⟩, ?_⟩
          · exact mem_filter.mpr ⟨mem_univ x, hzx⟩
          · ext w; simp
        · rintro ⟨B, ⟨⟨z, rfl⟩, x, hxB, hxv⟩, rfl⟩
          refine ⟨⟨z, ?_⟩, x, hxB, hxv⟩
          ext w; simp
      rw [himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    rw [hbij]
    have hdisj : Set.Pairwise (comps : Set (Finset Ω))
        (fun B₁ B₂ ↦ Disjoint (B₁.filter fun x ↦ X.color x v = i₄)
          (B₂.filter fun x ↦ X.color x v = i₄)) := by
      intro B₁ hB₁ B₂ hB₂ hne
      rcases mem_image.mp (mem_filter.mp hB₁).left with ⟨z₁, -, rfl⟩
      rcases mem_image.mp (mem_filter.mp hB₂).left with ⟨z₂, -, rfl⟩
      rw [disjoint_left]
      intro w hw₁ hw₂
      have h1 : X.WeakReach i₃ z₁ w := (mem_filter.mp (mem_filter.mp hw₁).left).right
      have h2 : X.WeakReach i₃ z₂ w := (mem_filter.mp (mem_filter.mp hw₂).left).right
      apply hne
      ext u
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hu ↦ X.weakReach_trans i₃ h2 (X.weakReach_trans i₃ (X.weakReach_symm i₃ h1) hu),
        fun hu ↦ X.weakReach_trans i₃ h1 (X.weakReach_trans i₃ (X.weakReach_symm i₃ h2) hu)⟩
    have hunion : comps.biUnion (fun B ↦ B.filter fun x ↦ X.color x v = i₄) =
        univ.filter fun x ↦ X.color x v = i₄ := by
      ext x
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, -, -, hxv⟩; exact hxv
      · intro hxv
        refine ⟨univ.filter fun w : Ω ↦ X.WeakReach i₃ x w, ?_, ?_, hxv⟩
        · exact mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ x, rfl⟩,
            x, mem_filter.mpr ⟨mem_univ x, X.weakReach_refl i₃ x⟩, hxv⟩
        · exact mem_filter.mpr ⟨mem_univ x, X.weakReach_refl i₃ x⟩
    have hconst : ∀ B ∈ comps, #(B.filter fun x ↦ X.color x v = i₄) = q := by
      intro B hB
      rcases mem_filter.mp hB with ⟨hBimg, x, hxB, hxv⟩
      rcases mem_image.mp hBimg with ⟨z, -, rfl⟩
      have hzx : X.WeakReach i₃ z x := (mem_filter.mp hxB).right
      have hcoe : #((univ.filter fun w : Ω ↦ X.WeakReach i₃ z w).filter fun w ↦ X.color w v = i₄) =
          {w : Ω | X.WeakReach i₃ x w ∧ X.color w v = i₄}.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext w
        simp only [mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hzw, hwv⟩ ↦ ⟨X.weakReach_trans i₃ (X.weakReach_symm i₃ hzx) hzw, hwv⟩,
          fun ⟨hxw, hwv⟩ ↦ ⟨X.weakReach_trans i₃ hzx hxw, hwv⟩⟩
      rw [hcoe]
      exact X.lem_comp_otherside hxv h₀
    calc #comps * q
        = ∑ _B ∈ comps, q := by rw [sum_const, smul_eq_mul]
      _ = ∑ B ∈ comps, #(B.filter fun x ↦ X.color x v = i₄) := (sum_congr rfl hconst).symm
      _ = #(comps.biUnion fun B ↦ B.filter fun x ↦ X.color x v = i₄) :=
            (card_biUnion hdisj).symm
      _ = X.inDeg i₄ v := by rw [hunion, inDeg]
  have h1 := hcount y
  have h2 := hcount y'
  have hin : X.inDeg i₄ y = X.inDeg i₄ y' := by
    rw [X.inDeg_eq_p, X.inDeg_eq_p, hy, hy']
  exact Nat.eq_of_mul_eq_mul_right hqpos (h1.trans (hin.trans h2.symm))

/-! ### Twins in classical coherent configurations (`obs:weakstrong` – `cor:wt-equi`) -/

/-- Weak twins in a coherent configuration have the same vertex color. -/
theorem obs_weak_twins_vcolor {x y : Ω} (h : WeakTwins X.ccAut x y) :
    X.vcolor x = X.vcolor y := by
  obtain ⟨hxy, hs | ⟨z, hzx, hzy, hz⟩⟩ := weakTwins_iff.mp h
  · have := X.mem_ccAut.mp hs x x
    simpa [vcolor] using this.symm
  · have := X.mem_ccAut.mp hz x x
    rw [cyc3_apply_left hxy hzx.symm] at this
    exact this.symm

/-- **Observation `obs:weakstrong`.** In a classical coherent configuration, any four (or more)
pairwise weak twins are pairwise strong twins. -/
theorem obs_weakstrong {Ψ : Finset Ω} (hΨ : 4 ≤ #Ψ) (hW : WeaklySymmetrical X.ccAut Ψ) :
    StronglySymmetrical X.ccAut Ψ :=
  prop_alt_sym _ hΨ hW

/-- Explicit criterion for `swap x y ∈ X.ccAut`. -/
private lemma swap_mem_ccAut_iff {x y : Ω} (_hxy : x ≠ y) :
    swap x y ∈ X.ccAut ↔
      X.vcolor x = X.vcolor y ∧ X.color x y = X.color y x ∧
        ∀ w : Ω, w ≠ x → w ≠ y → X.color w x = X.color w y := by
  rw [X.mem_ccAut]
  constructor
  · intro h
    refine ⟨?_, ?_, fun w hwx hwy ↦ ?_⟩
    · have := h x x; simpa [vcolor] using this.symm
    · have := h x y; simpa using this.symm
    · have := h w x
      rw [swap_apply_of_ne_of_ne hwx hwy, swap_apply_left] at this
      exact this.symm
  · rintro ⟨hv, hsym, hout⟩ u v
    by_cases hu : u = x <;> by_cases hv' : v = x
    · subst u; subst v; simpa [vcolor] using hv.symm
    · subst u
      by_cases hvy : v = y
      · subst v; simpa using hsym.symm
      · rw [swap_apply_left, swap_apply_of_ne_of_ne hv' hvy, X.color_swap v y, X.color_swap v x,
          hout v hv' hvy]
    · subst v
      by_cases huy : u = y
      · subst u; simpa using hsym
      · rw [swap_apply_of_ne_of_ne hu huy, swap_apply_left, hout u hu huy]
    · by_cases huy : u = y <;> by_cases hvy : v = y
      · subst u; subst v; simpa [vcolor] using hv
      · subst u
        rw [swap_apply_right, swap_apply_of_ne_of_ne hv' hvy, X.color_swap v x, X.color_swap v y,
          hout v hv' hvy]
      · subst v
        rw [swap_apply_of_ne_of_ne hu huy, swap_apply_right, hout u hu huy]
      · rw [swap_apply_of_ne_of_ne hu huy, swap_apply_of_ne_of_ne hv' hvy]

/-- **Lemma `st-char` (Strong twin characterization).** Let `x ≠ y`, `l = c(x, x)`, and
`i = c(x, y)`. Then `x` and `y` are strong twins iff:
(a) `i = i⁻`,
(b) `p(i, i, i) + 1 = p(i, i, l)`, and
(c) `∀ j, j ≠ l → j ≠ i → p(j⁻, j, l) = p(j⁻, j, i)`. -/
theorem lem_st_char {x y : Ω} (hxy : x ≠ y) :
    StrongTwins X.ccAut x y ↔
      X.color x y = X.inv (X.color x y) ∧
        X.p (X.color x y) (X.color x y) (X.color x y) + 1 =
          X.p (X.color x y) (X.color x y) (X.vcolor x) ∧
        ∀ j : ι, j ≠ X.vcolor x → j ≠ X.color x y →
          X.p (X.inv j) j (X.vcolor x) = X.p (X.inv j) j (X.color x y) := by
  set l := X.vcolor x
  set i := X.color x y
  have hil : i ≠ l := fun h ↦ hxy (X.diag_sep x x y h.symm)
  rw [strongTwins_iff, and_iff_right hxy, X.swap_mem_ccAut_iff hxy]
  constructor
  · rintro ⟨hv, hsym, hout⟩
    have hi_inv : i = X.inv i := by rw [← X.color_swap x y]; exact hsym
    refine ⟨hi_inv, ?_, ?_⟩
    · rw [show i = X.color x y from rfl, show l = X.color x x from rfl,
        ← X.coherent x y i i, ← X.coherent x x i i]
      have hset : insert y (univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z y = i) =
          univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z x = i := by
        ext z
        simp only [mem_insert, mem_filter, mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨hxz, hzy⟩)
          · exact ⟨rfl, hsym.symm⟩
          · have hzx : z ≠ x := fun h ↦ hil (by rw [← hxz, h]; rfl)
            have hzy' : z ≠ y := fun h ↦ hil (by rw [← hzy, h, ← vcolor, ← hv])
            exact ⟨hxz, by rw [hout z hzx hzy']; exact hzy⟩
        · rintro ⟨hxz, hzx⟩
          by_cases hzy' : z = y
          · exact Or.inl hzy'
          · have hzx' : z ≠ x := fun h ↦ hil (by rw [← hxz, h]; rfl)
            exact Or.inr ⟨hxz, by rw [← hout z hzx' hzy']; exact hzx⟩
      have hynot : y ∉ (univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z y = i) := by
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro _ h
        exact hil (by rw [← h, ← vcolor, ← hv])
      rw [← hset, card_insert_of_notMem hynot]
    · intro j hjl hji
      rw [show l = X.color x x from rfl, show i = X.color x y from rfl,
        ← X.coherent x x (X.inv j) j, ← X.coherent x y (X.inv j) j]
      congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        have hzx : z ≠ x := fun h ↦ hjl (by rw [← h2, h]; rfl)
        have hzy : z ≠ y := fun h ↦ hji (by
          have h1' : X.color x y = X.inv j := h ▸ h1
          have h1'' : X.color y x = j := by rw [X.color_swap, h1', X.inv_inv]
          exact h1''.symm.trans hsym.symm)
        exact ⟨h1, by rw [← hout z hzx hzy]; exact h2⟩
      · rintro ⟨h1, h2⟩
        have hzx : z ≠ x := fun h ↦ hjl (by
          have h1' : X.vcolor x = X.inv j := h ▸ h1
          have := congrArg X.inv h1'
          rw [X.inv_inv, X.inv_vcolor] at this
          exact this.symm)
        have hzy : z ≠ y := fun h ↦ hjl (by rw [← h2, h, ← vcolor, ← hv])
        exact ⟨h1, by rw [hout z hzx hzy]; exact h2⟩
  · rintro ⟨hi_inv, hp_i, hp_j⟩
    have hsym : X.color x y = X.color y x := by rw [X.color_swap x y, ← hi_inv]
    have hv : X.vcolor x = X.vcolor y := X.obs_vx_color_left hsym
    refine ⟨hv, hsym, fun w hwx hwy ↦ ?_⟩
    set j := X.color w x
    have hjl : j ≠ l := fun h ↦ hwx (X.diag_sep x w x h.symm)
    have hxw : X.color x w = X.inv j := by rw [X.color_swap]
    by_cases hji : j = i
    · have hsub : insert y (univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z y = i) ⊆
          univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z x = i := by
        intro z hz
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hz ⊢
        rcases hz with rfl | ⟨hxz, hzy⟩
        · exact ⟨rfl, hsym.symm⟩
        · exact ⟨hxz, by rw [X.color_swap, hxz, ← hi_inv]⟩
      have hynot : y ∉ (univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z y = i) := by
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro _ h
        exact hil (by rw [← h, ← vcolor, ← hv])
      have hcard : #(insert y (univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z y = i)) =
          #(univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z x = i) := by
        rw [card_insert_of_notMem hynot, X.coherent x y i i, X.coherent x x i i]
        exact hp_i
      have heq := eq_of_subset_of_card_le hsub hcard.ge
      have hwmem : w ∈ insert y (univ.filter fun z : Ω ↦ X.color x z = i ∧ X.color z y = i) := by
        rw [heq]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨by rw [hxw, hji, ← hi_inv], hji⟩
      rcases mem_insert.mp hwmem with rfl | hw'
      · exact absurd rfl hwy
      · exact hji.trans (mem_filter.mp hw').right.right.symm
    · have hsub : (univ.filter fun z : Ω ↦ X.color x z = X.inv j ∧ X.color z y = j) ⊆
          univ.filter fun z : Ω ↦ X.color x z = X.inv j ∧ X.color z x = j := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        exact ⟨hz.left, by rw [X.color_swap, hz.left, X.inv_inv]⟩
      have hcard : #(univ.filter fun z : Ω ↦ X.color x z = X.inv j ∧ X.color z y = j) =
          #(univ.filter fun z : Ω ↦ X.color x z = X.inv j ∧ X.color z x = j) := by
        rw [X.coherent x y (X.inv j) j, X.coherent x x (X.inv j) j]
        exact (hp_j j hjl hji).symm
      have heq := eq_of_subset_of_card_le hsub hcard.ge
      have hwmem : w ∈ (univ.filter fun z : Ω ↦ X.color x z = X.inv j ∧ X.color z y = j) := by
        rw [heq]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hxw, rfl⟩
      exact (mem_filter.mp hwmem).right.right.symm

/-- **Corollary `cor:st-aware` (Strong-twin awareness).** If `c(x) = c(u)` and `x, y` are strong
twins, then `u, v` are strong twins iff `c(u, v) = c(x, y)`. -/
theorem cor_st_aware {x y u v : Ω} (hv : X.vcolor x = X.vcolor u)
    (hxy : StrongTwins X.ccAut x y) :
    StrongTwins X.ccAut u v ↔ X.color u v = X.color x y := by
  have hxy_ne : x ≠ y := (strongTwins_iff.mp hxy).left
  have hchar := (X.lem_st_char hxy_ne).mp hxy
  constructor
  · intro huv
    by_contra hne
    obtain ⟨w, hwu⟩ := X.exists_color_eq_of_vcolor_eq (x := x) (y := y) hv.symm
    have huw_ne : u ≠ w := fun h ↦ hxy_ne (X.diag_sep u x y (by rw [← hwu, h]))
    have huw : StrongTwins X.ccAut u w := by
      rw [X.lem_st_char huw_ne, hwu, ← hv]
      exact hchar
    have hvw_ne : v ≠ w := fun h ↦ hne (h ▸ hwu)
    have hvw : StrongTwins X.ccAut v w := by
      have h1 := (strongTwins_equivalence (G := X.ccAut)).trans
        (Or.inr huv.symm) (Or.inr huw)
      exact h1.resolve_left hvw_ne
    have hswap := (strongTwins_iff.mp hvw).right
    have heq := X.mem_ccAut.mp hswap u v
    have huv_ne : u ≠ v := (strongTwins_iff.mp huv).left
    rw [swap_apply_of_ne_of_ne huv_ne huw_ne, swap_apply_left] at heq
    exact hne (heq.symm.trans hwu)
  · intro heq
    have huv_ne : u ≠ v := fun h ↦ hxy_ne (X.diag_sep u x y (by rw [← heq, h]))
    rw [X.lem_st_char huv_ne, heq, ← hv]
    exact hchar

/-- **Corollary `cor:st-equi` (Strong-twin equipartition).** Every vertex-color class containing
strong twins is equipartitioned by its strong-twin equivalence classes. -/
theorem cor_st_equi {x y u u' : Ω}
    (hxy : StrongTwins X.ccAut x y)
    (hu : X.vcolor u = X.vcolor x) (hu' : X.vcolor u' = X.vcolor x) :
    {v : Ω | u = v ∨ StrongTwins X.ccAut u v}.ncard =
      {v : Ω | u' = v ∨ StrongTwins X.ccAut u' v}.ncard := by
  have h1 : ∀ a b : Ω, X.vcolor a = X.vcolor x →
      ((a = b ∨ StrongTwins X.ccAut a b) ↔
        X.color a b = X.vcolor x ∨ X.color a b = X.color x y) := by
    intro a b ha
    rw [X.cor_st_aware ha.symm hxy]
    constructor
    · rintro (rfl | h)
      · exact Or.inl ha
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (X.diag_sep x a b h.symm)
      · exact Or.inr h
  have hset : ∀ a : Ω, X.vcolor a = X.vcolor x →
      {v : Ω | a = v ∨ StrongTwins X.ccAut a v} =
        {v : Ω | X.color a v = X.vcolor x ∨ X.color a v = X.color x y} := by
    intro a ha
    ext v
    exact h1 a v ha
  rw [hset u hu, hset u' hu']
  exact X.ncard_setOf_eq_of_vcolor_eq
    (fun a b ↦ X.color a b = X.vcolor x ∨ X.color a b = X.color x y)
    (fun _ _ _ _ h ↦ by rw [h]) (hu.trans hu'.symm)

/-- **Lemma `lem:wt-char` (Weak twin characterization).** Let `x ≠ y`, `l = c(x, x)`, and
`i = c(x, y)`. Then `x` and `y` are weak but not strong twins iff:
(a) `i⁻ ≠ i`,
(b) `p(i⁻, i⁻, i) = 1`,
(c) `p(i, i, i) = 0`,
(d) `outDeg i x = 1` and `inDeg i x = 1`, and
(e) `∀ j, j ≠ l → j ≠ i → j ≠ i⁻ → p(j⁻, j, l) = p(j⁻, j, i)`. -/
theorem lem_wt_char {x y : Ω} (hxy : x ≠ y) :
    (WeakTwins X.ccAut x y ∧ ¬StrongTwins X.ccAut x y) ↔
      X.inv (X.color x y) ≠ X.color x y ∧
        X.p (X.inv (X.color x y)) (X.inv (X.color x y)) (X.color x y) = 1 ∧
        X.p (X.color x y) (X.color x y) (X.color x y) = 0 ∧
        X.outDeg (X.color x y) x = 1 ∧ X.inDeg (X.color x y) x = 1 ∧
        ∀ j : ι, j ≠ X.vcolor x → j ≠ X.color x y → j ≠ X.inv (X.color x y) →
          X.p (X.inv j) j (X.vcolor x) = X.p (X.inv j) j (X.color x y) := by
  set l := X.vcolor x
  set i := X.color x y
  have hil : i ≠ l := fun h ↦ hxy (X.diag_sep x x y h.symm)
  constructor
  · rintro ⟨hW, hnotS⟩
    obtain ⟨-, hs | ⟨z, hzx, hzy, hz⟩⟩ := weakTwins_iff.mp hW
    · exact absurd (strongTwins_iff.mpr ⟨hxy, hs⟩) hnotS
    have hcyz : X.color y z = i := by
      have := X.mem_ccAut.mp hz x y
      rwa [cyc3_apply_left hxy hzx.symm, cyc3_apply_mid hzx.symm hzy.symm] at this
    have hczx : X.color z x = i := by
      have := X.mem_ccAut.mp hz y z
      rwa [cyc3_apply_mid hzx.symm hzy.symm, cyc3_apply_right, hcyz] at this
    have hvx : X.vcolor x = X.vcolor y := X.obs_weak_twins_vcolor hW
    have hout : ∀ w : Ω, w ≠ x → w ≠ y → w ≠ z →
        X.color w x = X.color w y ∧ X.color w y = X.color w z := by
      intro w hwx hwy hwz
      have h1 := X.mem_ccAut.mp hz w x
      rw [cyc3_apply_of_ne hwx hwy hwz, cyc3_apply_left hxy hzx.symm] at h1
      have h2 := X.mem_ccAut.mp hz w y
      rw [cyc3_apply_of_ne hwx hwy hwz, cyc3_apply_mid hzx.symm hzy.symm] at h2
      exact ⟨h1.symm, h2.symm⟩
    have hi_ne : X.inv i ≠ i := by
      intro heq
      apply hnotS
      rw [strongTwins_iff, and_iff_right hxy, X.swap_mem_ccAut_iff hxy]
      refine ⟨hvx, by rw [X.color_swap x y, heq], fun w hwx hwy ↦ ?_⟩
      by_cases hwz : w = z
      · subst hwz
        rw [hczx, X.color_swap y w, hcyz, heq]
      · exact (hout w hwx hwy hwz).left
    have hpi_inv : X.p (X.inv i) (X.inv i) i = 1 := by
      rw [← X.coherent x y (X.inv i) (X.inv i)]
      have hset : (univ.filter fun w : Ω ↦ X.color x w = X.inv i ∧ X.color w y = X.inv i) =
          {z} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hxw, hwy'⟩
          by_contra hwz
          have hwx : w ≠ x := fun h ↦ hil (by
            have h1 : X.vcolor x = X.inv i := h ▸ hxw
            have := congrArg X.inv h1
            rw [X.inv_vcolor, X.inv_inv] at this
            exact this.symm)
          have hwy : w ≠ y := fun h ↦ hil (by
            have h1 : X.vcolor y = X.inv i := h ▸ hwy'
            have := congrArg X.inv h1
            rw [X.inv_vcolor, X.inv_inv, ← hvx] at this
            exact this.symm)
          have hwx_eq : X.color w x = i := by rw [X.color_swap, hxw, X.inv_inv]
          have := (hout w hwx hwy hwz).left
          rw [hwx_eq, hwy'] at this
          exact hi_ne this.symm
        · rintro rfl
          exact ⟨by rw [X.color_swap, hczx], by rw [X.color_swap, hcyz]⟩
      rw [hset, card_singleton]
    have hpi0 : X.p i i i = 0 := by
      rw [← X.coherent x y i i, card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      rcases (mem_filter.mp hw).right with ⟨hxw, hwy'⟩
      have hwx : w ≠ x := fun h ↦ hil (by rw [← hxw, h]; rfl)
      have hwy : w ≠ y := fun h ↦ hil (by rw [← hwy', h, ← vcolor, ← hvx])
      have hwz : w ≠ z := fun h ↦ hi_ne (by
        have h1 : X.color z x = X.inv i := by rw [X.color_swap, ← h, hxw]
        rw [hczx] at h1
        exact h1.symm)
      have hwx_eq : X.color w x = X.inv i := by rw [X.color_swap, hxw]
      have := (hout w hwx hwy hwz).left
      rw [hwx_eq, hwy'] at this
      exact hi_ne this
    have hout1 : X.outDeg i x = 1 := by
      have hset : (univ.filter fun w : Ω ↦ X.color x w = i) = {y} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hxw
          by_contra hwy
          have hwx : w ≠ x := fun h ↦ hil (by rw [← hxw, h]; rfl)
          have hwz : w ≠ z := fun h ↦ hi_ne (by
            have h1 : X.color z x = X.inv i := by rw [X.color_swap, ← h, hxw]
            rw [hczx] at h1
            exact h1.symm)
          have hyw : X.color y w = i := by
            rw [X.color_swap w y, ← (hout w hwx hwy hwz).left, ← X.color_swap w x, hxw]
          have hpos : 0 < X.p i i (X.color x w) := by
            rw [← X.coherent x w i i]
            exact card_pos.mpr ⟨y, by simp [hyw, i]⟩
          rw [hxw] at hpos
          omega
        · rintro rfl; rfl
      rw [outDeg, hset, card_singleton]
    have hin1 : X.inDeg i x = 1 := by
      have hset : (univ.filter fun w : Ω ↦ X.color w x = i) = {z} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hwx'
          by_contra hwz
          have hwx : w ≠ x := fun h ↦ hil (by rw [← hwx', h]; rfl)
          have hwy : w ≠ y := fun h ↦ hi_ne (by
            have h1 : X.color y x = i := h ▸ hwx'
            rw [X.color_swap x y] at h1
            exact h1)
          have hwy' : X.color w y = i := (hout w hwx hwy hwz).left.symm.trans hwx'
          have hpos : 0 < X.p i i (X.color w y) := by
            rw [← X.coherent w y i i]
            exact card_pos.mpr ⟨x, by simp [hwx', i]⟩
          rw [hwy'] at hpos
          omega
        · rintro rfl; exact hczx
      rw [inDeg, hset, card_singleton]
    refine ⟨hi_ne, hpi_inv, hpi0, hout1, hin1, fun j hjl hji hji' ↦ ?_⟩
    rw [show l = X.color x x from rfl, show i = X.color x y from rfl,
      ← X.coherent x x (X.inv j) j, ← X.coherent x y (X.inv j) j]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hwx : w ≠ x := fun h ↦ hjl (by rw [← h2, h]; rfl)
      have hwy : w ≠ y := fun h ↦ hji' (by rw [← h2, h, X.color_swap])
      have hwz : w ≠ z := fun h ↦ hji (by rw [← h2, h, hczx])
      exact ⟨h1, (hout w hwx hwy hwz).left.symm.trans h2⟩
    · rintro ⟨h1, h2⟩
      have hwx : w ≠ x := fun h ↦ hjl (by
        have h1' : X.vcolor x = X.inv j := h ▸ h1
        have := congrArg X.inv h1'
        rw [X.inv_vcolor, X.inv_inv] at this
        exact this.symm)
      have hwy : w ≠ y := fun h ↦ hjl (by rw [← h2, h, ← vcolor, ← hvx])
      have hwz : w ≠ z := fun h ↦ hji (by
        have h1' : X.color x z = X.inv j := h ▸ h1
        have h2' : X.color z x = j := by rw [X.color_swap, h1', X.inv_inv]
        exact h2'.symm.trans hczx)
      exact ⟨h1, (hout w hwx hwy hwz).left.trans h2⟩
  · rintro ⟨hi_ne, hpi_inv, -, hout1, hin1, hp_j⟩
    have hpos : 0 < X.p (X.inv i) (X.inv i) i := by omega
    rw [← X.coherent x y (X.inv i) (X.inv i)] at hpos
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    rcases (mem_filter.mp hz).right with ⟨hxz, hzy⟩
    have hczx : X.color z x = i := by rw [X.color_swap, hxz, X.inv_inv]
    have hcyz : X.color y z = i := by rw [X.color_swap, hzy, X.inv_inv]
    have hzx : z ≠ x := fun h ↦ hil (by rw [← hczx, h]; rfl)
    have hvx : X.vcolor x = X.vcolor y := X.obs_vx_color_left hcyz.symm
    have hzy_ne : z ≠ y := fun h ↦ hil (by
      have hcy : X.vcolor y = i := h ▸ hcyz
      exact hcy.symm.trans hvx.symm)
    have hvz : X.vcolor z = l := X.obs_vx_color_left hczx
    have hstep : ∀ (a b c : Ω), X.color a b = i → X.color b c = i → X.color c a = i →
        ∀ w : Ω, w ≠ a → w ≠ b → w ≠ c → X.color w a = X.color w b := by
      intro a b c hab hbc hca w hwa hwb hwc
      have hva : X.vcolor a = l := X.obs_vx_color_left hab
      set j := X.color w a
      have hjl : j ≠ l := fun h ↦ hwa (X.diag_sep a w a (by rw [← vcolor, hva, ← h]))
      have hji : j ≠ i := fun h ↦ by
        have h1 : X.inDeg i a = 1 := by rw [X.inDeg_eq_p, hva, ← X.inDeg_eq_p]; exact hin1
        have hmem_c : c ∈ (univ.filter fun u : Ω ↦ X.color u a = i) := by simp [hca]
        have hmem_w : w ∈ (univ.filter fun u : Ω ↦ X.color u a = i) := by simp [j, h]
        exact hwc (card_le_one.mp h1.le w hmem_w c hmem_c)
      have hji' : j ≠ X.inv i := fun h ↦ by
        have h1 : X.outDeg i a = 1 := by rw [X.outDeg_eq_p, hva, ← X.outDeg_eq_p]; exact hout1
        have hmem_b : b ∈ (univ.filter fun u : Ω ↦ X.color a u = i) := by simp [hab]
        have hmem_w : w ∈ (univ.filter fun u : Ω ↦ X.color a u = i) := by
          simp only [mem_filter, mem_univ, true_and]
          rw [X.color_swap, show X.color w a = X.inv i from h, X.inv_inv]
        exact hwb (card_le_one.mp h1.le w hmem_w b hmem_b)
      have hsub : (univ.filter fun u : Ω ↦ X.color a u = X.inv j ∧ X.color u b = j) ⊆
          univ.filter fun u : Ω ↦ X.color a u = X.inv j ∧ X.color u a = j := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact ⟨hu.left, by rw [X.color_swap, hu.left, X.inv_inv]⟩
      have hcard : #(univ.filter fun u : Ω ↦ X.color a u = X.inv j ∧ X.color u b = j) =
          #(univ.filter fun u : Ω ↦ X.color a u = X.inv j ∧ X.color u a = j) := by
        rw [X.coherent a b (X.inv j) j, X.coherent a a (X.inv j) j, hab, ← vcolor, hva]
        exact (hp_j j hjl hji hji').symm
      have heq := eq_of_subset_of_card_le hsub hcard.ge
      have hwmem : w ∈ (univ.filter fun u : Ω ↦ X.color a u = X.inv j ∧ X.color u b = j) := by
        rw [heq]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨by rw [X.color_swap], rfl⟩
      exact (mem_filter.mp hwmem).right.right.symm
    have hcyc : cyc3 x y z ∈ X.ccAut := by
      rw [X.mem_ccAut]
      intro u v
      have hwx : ∀ w : Ω, w ≠ x → w ≠ y → w ≠ z → X.color w x = X.color w y :=
        hstep x y z rfl hcyz hczx
      have hwy : ∀ w : Ω, w ≠ x → w ≠ y → w ≠ z → X.color w y = X.color w z :=
        fun w h1 h2 h3 ↦ hstep y z x hcyz hczx rfl w h2 h3 h1
      have h1 : cyc3 x y z x = y := cyc3_apply_left hxy hzx.symm
      have h2 : cyc3 x y z y = z := cyc3_apply_mid hzx.symm hzy_ne.symm
      have h3 : cyc3 x y z z = x := cyc3_apply_right
      by_cases hux : u = x
      · subst u; rw [h1]
        by_cases hvx' : v = x
        · subst v; rw [h1]; exact hvx.symm
        · by_cases hvy' : v = y
          · subst v; rw [h2]; exact hcyz
          · by_cases hvz' : v = z
            · subst v; rw [h3, X.color_swap x y, X.color_swap z x, hczx]
            · rw [cyc3_apply_of_ne hvx' hvy' hvz', X.color_swap v y, X.color_swap v x,
                hwx v hvx' hvy' hvz']
      · by_cases huy : u = y
        · subst u; rw [h2]
          by_cases hvx' : v = x
          · subst v; rw [h1, X.color_swap y z, hcyz, X.color_swap x y]
          · by_cases hvy' : v = y
            · subst v; rw [h2]; exact hvz.trans hvx
            · by_cases hvz' : v = z
              · subst v; rw [h3, hczx, hcyz]
              · rw [cyc3_apply_of_ne hvx' hvy' hvz', X.color_swap v z, X.color_swap v y,
                  hwy v hvx' hvy' hvz']
        · by_cases huz : u = z
          · subst u; rw [h3]
            by_cases hvx' : v = x
            · subst v; rw [h1, hczx]
            · by_cases hvy' : v = y
              · subst v; rw [h2, hxz, hzy]
              · by_cases hvz' : v = z
                · subst v; rw [h3]; exact hvz.symm
                · rw [cyc3_apply_of_ne hvx' hvy' hvz', X.color_swap v x, X.color_swap v z,
                    hwx v hvx' hvy' hvz', hwy v hvx' hvy' hvz']
          · rw [cyc3_apply_of_ne hux huy huz]
            by_cases hvx' : v = x
            · subst v; rw [h1]; exact (hwx u hux huy huz).symm
            · by_cases hvy' : v = y
              · subst v; rw [h2]; exact (hwy u hux huy huz).symm
              · by_cases hvz' : v = z
                · subst v; rw [h3]; exact (hwx u hux huy huz).trans (hwy u hux huy huz)
                · rw [cyc3_apply_of_ne hvx' hvy' hvz']
    refine ⟨weakTwins_of_cyc3_mem hxy hzx.symm hzy_ne.symm hcyc, fun hS ↦ ?_⟩
    exact hi_ne ((X.lem_st_char hxy).mp hS).left.symm

/-- **Corollary `cor:wt-aware` (Weak-twin awareness).** If `c(x) = c(u)` and `x, y` are weak
twins, then `u, v` are weak twins iff `c(u, v) ∈ {c(x, y), c(y, x)}`. -/
theorem cor_wt_aware {x y u v : Ω} (hv : X.vcolor x = X.vcolor u)
    (hxy : WeakTwins X.ccAut x y) :
    WeakTwins X.ccAut u v ↔ X.color u v = X.color x y ∨ X.color u v = X.color y x := by
  by_cases hS : StrongTwins X.ccAut x y
  · have hsym : X.color x y = X.color y x :=
      ((X.swap_mem_ccAut_iff (strongTwins_iff.mp hS).left).mp
        (strongTwins_iff.mp hS).right).right.left
    rw [← hsym, or_self, ← X.cor_st_aware hv hS]
    refine ⟨fun huv ↦ ?_, StrongTwins.weakTwins⟩
    by_contra hnotS
    obtain ⟨w, hwu⟩ := X.exists_color_eq_of_vcolor_eq (x := x) (y := y) hv.symm
    have huw : StrongTwins X.ccAut u w := (X.cor_st_aware hv hS).mpr hwu
    have huv_ne : u ≠ v := (weakTwins_iff.mp huv).left
    have huw_ne : u ≠ w := (strongTwins_iff.mp huw).left
    have hvw_ne : v ≠ w := fun h ↦ hnotS (h ▸ huw)
    have hswap : swap u w ∈ X.ccAut := (strongTwins_iff.mp huw).right
    have hvw : WeakTwins X.ccAut v w :=
      ((weakTwins_equivalence (G := X.ccAut)).trans (Or.inr huv.symm)
        (Or.inr huw.weakTwins)).resolve_left hvw_ne
    have hcyc := cyc3_mem_of_weakTwins huv_ne huw_ne hvw_ne huv hvw huw.weakTwins
    have hswap_uv : swap u v ∈ X.ccAut := by
      have hprod : cyc3 u v w * swap u w = swap v w := by
        ext a; simp only [cyc3_def, Perm.mul_apply, swap_apply_def]; grind
      have hvw_s : swap v w ∈ X.ccAut := hprod ▸ X.ccAut.mul_mem hcyc hswap
      have hconj : swap u w * swap v w * swap u w = swap u v := by
        ext a; simp only [Perm.mul_apply, swap_apply_def]; grind
      exact hconj ▸ X.ccAut.mul_mem (X.ccAut.mul_mem hswap hvw_s) hswap
    exact hnotS (strongTwins_iff.mpr ⟨huv_ne, hswap_uv⟩)
  · have hxy_ne : x ≠ y := (weakTwins_iff.mp hxy).left
    have hchar := (X.lem_wt_char hxy_ne).mp ⟨hxy, hS⟩
    constructor
    · intro huv
      by_cases h1 : X.color u v = X.color x y
      · exact Or.inl h1
      · refine Or.inr ?_
        obtain ⟨w, hwu⟩ := X.exists_color_eq_of_vcolor_eq (x := x) (y := y) hv.symm
        have huw_ne : u ≠ w := fun h ↦ hxy_ne (X.diag_sep u x y (by rw [← hwu, h]))
        have huw : WeakTwins X.ccAut u w := by
          have : WeakTwins X.ccAut u w ∧ ¬StrongTwins X.ccAut u w := by
            rw [X.lem_wt_char huw_ne, hwu, X.outDeg_eq_p, X.inDeg_eq_p, ← hv, ← X.outDeg_eq_p,
              ← X.inDeg_eq_p]
            exact hchar
          exact this.left
        have hvw_ne : v ≠ w := fun h ↦ h1 (h ▸ hwu)
        have huv_ne : u ≠ v := (weakTwins_iff.mp huv).left
        have hvw : WeakTwins X.ccAut v w :=
          ((weakTwins_equivalence (G := X.ccAut)).trans (Or.inr huv.symm)
            (Or.inr huw)).resolve_left hvw_ne
        have hcyc := cyc3_mem_of_weakTwins huv_ne huw_ne hvw_ne huv hvw huw
        have hrot : cyc3 u w v ∈ X.ccAut := by
          have hinv_cyc : cyc3 v u w ∈ X.ccAut := cyc3_mem_swap huv_ne huw_ne hvw_ne hcyc
          exact cyc3_mem_rotate huv_ne.symm hvw_ne huw_ne hinv_cyc
        have hvu : X.color v u = X.color x y := by
          have heq1 := X.mem_ccAut.mp hrot u w
          rw [cyc3_apply_left huw_ne huv_ne, cyc3_apply_mid huv_ne hvw_ne.symm, hwu] at heq1
          have heq2 := X.mem_ccAut.mp hrot w v
          rw [cyc3_apply_mid huv_ne hvw_ne.symm, cyc3_apply_right, heq1] at heq2
          exact heq2
        rw [X.color_swap, hvu, ← X.color_swap]
    · rintro (heq | heq)
      · have huv_ne : u ≠ v := fun h ↦ hxy_ne (X.diag_sep u x y (by rw [← heq, h]))
        have : WeakTwins X.ccAut u v ∧ ¬StrongTwins X.ccAut u v := by
          rw [X.lem_wt_char huv_ne, heq, X.outDeg_eq_p, X.inDeg_eq_p, ← hv, ← X.outDeg_eq_p,
            ← X.inDeg_eq_p]
          exact hchar
        exact this.left
      · have hvu : X.color v u = X.color x y := by
          rw [X.color_swap, heq, X.color_swap, X.inv_inv]
        have hvu_ne : v ≠ u := fun h ↦ hxy_ne (X.diag_sep v x y (by rw [← hvu, h]))
        have hvv : X.vcolor v = X.vcolor x := X.obs_vx_color_left hvu
        have : WeakTwins X.ccAut v u ∧ ¬StrongTwins X.ccAut v u := by
          rw [X.lem_wt_char hvu_ne, hvu, X.outDeg_eq_p, X.inDeg_eq_p, hvv, ← X.outDeg_eq_p,
            ← X.inDeg_eq_p]
          exact hchar
        exact this.left.symm

/-- **Corollary `cor:wt-equi` (Weak-twin equipartition).** Every vertex-color class containing
weak twins is equipartitioned by its weak-twin equivalence classes. -/
theorem cor_wt_equi {x y u u' : Ω}
    (hxy : WeakTwins X.ccAut x y)
    (hu : X.vcolor u = X.vcolor x) (hu' : X.vcolor u' = X.vcolor x) :
    {v : Ω | u = v ∨ WeakTwins X.ccAut u v}.ncard =
      {v : Ω | u' = v ∨ WeakTwins X.ccAut u' v}.ncard := by
  have h1 : ∀ a b : Ω, X.vcolor a = X.vcolor x →
      ((a = b ∨ WeakTwins X.ccAut a b) ↔
        X.color a b = X.vcolor x ∨ X.color a b = X.color x y ∨ X.color a b = X.color y x) := by
    intro a b ha
    rw [X.cor_wt_aware ha.symm hxy]
    constructor
    · rintro (rfl | h)
      · exact Or.inl ha
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (X.diag_sep x a b h.symm)
      · exact Or.inr h
  have hset : ∀ a : Ω, X.vcolor a = X.vcolor x →
      {v : Ω | a = v ∨ WeakTwins X.ccAut a v} =
        {v : Ω | X.color a v = X.vcolor x ∨ X.color a v = X.color x y ∨
          X.color a v = X.color y x} := by
    intro a ha
    ext v
    exact h1 a v ha
  rw [hset u hu, hset u' hu']
  exact X.ncard_setOf_eq_of_vcolor_eq
    (fun a b ↦ X.color a b = X.vcolor x ∨ X.color a b = X.color x y ∨ X.color a b = X.color y x)
    (fun _ _ _ _ h ↦ by rw [h]) (hu.trans hu'.symm)

end ClassicalCC

end Papers.arxiv_1512_03547
