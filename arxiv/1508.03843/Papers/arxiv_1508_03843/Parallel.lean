module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko A. Rodriguez, "The Gremlin Graph
   Traversal Machine and Language", arXiv:1508.03843v1, https://arxiv.org/abs/1508.03843v1, DOI:
   https://doi.org/10.1145/2815072.2815073. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1508_03843.Universal

/-!
# Parallel Universal and `G`-Encoded Gremlin Machines (`main.tex:638-649`)

This module formalizes Section 6.3 of Marko A. Rodriguez, *The Gremlin Graph Traversal Machine
and Language* (`arXiv:1508.03843v1`, `main.tex:638-649`):

* `Ψ`-indexed result extraction `resultPsi` (`main.tex:642-646`) isolating halted traversers of
  each concurrent traversal by `λ(t, psiId)`.
* General single-step diamond commutation `parallel_ugm_commute` for any two Universal Gremlin
  Machine threads operating on distinct traversers `tid₁ ≠ tid₂` at distinct data vertices
  `v₁ ≠ v₂` inside a shared `UGMGraph`.
* Co-located multi-machine execution (`encodeTwoTM5InGraph`, `ugmStep_twoTM5_left`), arbitrary
  interleaving schedule invariance (`parallel_two_tm5_schedule_invariant`), and a concrete
  concurrent 3-state Busy Beaver witness (`parallel_busyBeaver3_witness`).
-/

public section

namespace Papers.arxiv_1508_03843

private theorem relatesInSteps_succ_head_iff' {α : Type*} {r : α → α → Prop} {a c : α} {n : ℕ} :
    Relation.RelatesInSteps r a c (n + 1) ↔
      ∃ b, r a b ∧ Relation.RelatesInSteps r b c n := by
  constructor
  · intro h
    induction n generalizing c with
    | zero =>
      cases h with
      | tail _ mid _ h0 hstep =>
        cases h0
        exact ⟨c, hstep, Relation.RelatesInSteps.refl c⟩
    | succ n ih =>
      cases h with
      | tail _ mid _ hprev hstep =>
        obtain ⟨b, hab, hbm⟩ := ih hprev
        exact ⟨b, hab, Relation.RelatesInSteps.tail _ _ _ _ hbm hstep⟩
  · rintro ⟨b, hab, hbc⟩
    exact Relation.RelatesInSteps.head _ _ _ _ hab hbc

/-! ## Section 6.3: Parallel Universal and `G`-Encoded Machines (`main.tex:638-649`) -/

section ParallelUniversalMachines

/-- `Ψ`-indexed result extraction (`main.tex:642-646`): collects every `μ(t)` for halted
traverser vertices `t ∈ verts` carrying `λ(t, label) = traverser`, `λ(t, psiId) = pid`, and
`λ(t, psi) = ∅` (`UGMHalted G tid`). -/
@[expose] noncomputable def resultPsi {V E S Q Γ : Type*}
    (G : UGMGraph V E S Q Γ) (pid : ℕ)
    (verts : Finset (UGMVertex V S)) (locs : Finset V) : Multiset V :=
  verts.val.bind fun u ↦
    match u with
    | .traverser tid =>
      @ite _
        (G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser) ∧
         G.vertexProp (.traverser tid) .psiId = some (.natVal pid) ∧
         UGMHalted G tid)
        (Classical.propDecidable _)
        (@Multiset.filter V (fun v ↦ UGMEdge.muEdge tid v ∈ G.edges)
          (fun _ ↦ Classical.propDecidable _) locs.val)
        0
    | _ => 0

/-- Active data vertex accessed (read or mutated) by a single `UGMStep`. -/
inductive UGMStepAt {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ] :
    UGMGraph V E S Q Γ → ℕ → V → UGMGraph V E S Q Γ → Prop
  | stepOut {G : UGMGraph V E S Q Γ} {tid : ℕ} {v v' : V} {e : E} {s s' : S}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opOut))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (he : UGMEdge.dataEdge e ∈ G.edges)
      (hsrc : G.src (.dataEdge e) = .data v)
      (hdst : G.dst (.dataEdge e) = .data v')
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStepAt G tid v (ugmAdvancePsi (ugmMoveMu G tid v v') tid s s')
  | stepIn {G : UGMGraph V E S Q Γ} {tid : ℕ} {v v' : V} {e : E} {s s' : S}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opIn))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (he : UGMEdge.dataEdge e ∈ G.edges)
      (hsrc : G.src (.dataEdge e) = .data v')
      (hdst : G.dst (.dataEdge e) = .data v)
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStepAt G tid v (ugmAdvancePsi (ugmMoveMu G tid v v') tid s s')
  | stepProperty {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {γ : Γ}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op (.opProperty γ)))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStepAt G tid v (ugmAdvancePsi (G.setVertexProp (.data v) .symbol (.sym γ)) tid s s')
  | stepWriteSack {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {q : Q}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op (.opWriteSack q)))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStepAt G tid v (ugmAdvancePsi (G.setVertexProp (.traverser tid) .sack (.state q)) tid s s')
  | stepBranchSymbol {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {γ : Γ}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opBranchSymbol))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hsym : G.vertexProp (.data v) .symbol = some (.sym γ))
      (hbr : UGMEdge.branchSym s γ s' ∈ G.edges) :
      UGMStepAt G tid v (ugmAdvancePsi G tid s s')
  | stepBranchSack {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {q : Q}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opBranchSack))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hsack : G.vertexProp (.traverser tid) .sack = some (.state q))
      (hbr : UGMEdge.branchSack s q s' ∈ G.edges) :
      UGMStepAt G tid v (ugmAdvancePsi G tid s s')
  | stepIncLoops {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {n : ℕ}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opIncLoops))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hloops : G.vertexProp (.traverser tid) .loops = some (.natVal n))
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStepAt G tid v
        (ugmAdvancePsi (G.setVertexProp (.traverser tid) .loops (.natVal (n + 1))) tid s s')
  | stepHalt {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s : S}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opHalt))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges) :
      UGMStepAt G tid v (G.dropEdge (.psiEdge tid s))

/-- `UGMStep G tid G'` holds iff `UGMStepAt G tid v G'` for some active location `v`. -/
theorem ugmStep_iff_exists_at {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ]
    {G G' : UGMGraph V E S Q Γ} {tid : ℕ} :
    UGMStep G tid G' ↔ ∃ v, UGMStepAt G tid v G' := by
  constructor
  · intro h
    cases h with
    | stepOut ht hs hop hmu hpsi he hsrc hdst hnext =>
      exact ⟨_, .stepOut ht hs hop hmu hpsi he hsrc hdst hnext⟩
    | stepIn ht hs hop hmu hpsi he hsrc hdst hnext =>
      exact ⟨_, .stepIn ht hs hop hmu hpsi he hsrc hdst hnext⟩
    | stepProperty ht hs hop hmu hpsi hnext =>
      exact ⟨_, .stepProperty ht hs hop hmu hpsi hnext⟩
    | stepWriteSack ht hs hop hmu hpsi hnext =>
      exact ⟨_, .stepWriteSack ht hs hop hmu hpsi hnext⟩
    | stepBranchSymbol ht hs hop hmu hpsi hsym hbr =>
      exact ⟨_, .stepBranchSymbol ht hs hop hmu hpsi hsym hbr⟩
    | stepBranchSack ht hs hop hmu hpsi hsack hbr =>
      exact ⟨_, .stepBranchSack ht hs hop hmu hpsi hsack hbr⟩
    | stepIncLoops ht hs hop hmu hpsi hloops hnext =>
      exact ⟨_, .stepIncLoops ht hs hop hmu hpsi hloops hnext⟩
    | stepHalt ht hs hop hmu hpsi =>
      exact ⟨_, .stepHalt ht hs hop hmu hpsi⟩
  · rintro ⟨_, h⟩
    cases h with
    | stepOut ht hs hop hmu hpsi he hsrc hdst hnext =>
      exact .stepOut ht hs hop hmu hpsi he hsrc hdst hnext
    | stepIn ht hs hop hmu hpsi he hsrc hdst hnext =>
      exact .stepIn ht hs hop hmu hpsi he hsrc hdst hnext
    | stepProperty ht hs hop hmu hpsi hnext =>
      exact .stepProperty ht hs hop hmu hpsi hnext
    | stepWriteSack ht hs hop hmu hpsi hnext =>
      exact .stepWriteSack ht hs hop hmu hpsi hnext
    | stepBranchSymbol ht hs hop hmu hpsi hsym hbr =>
      exact .stepBranchSymbol ht hs hop hmu hpsi hsym hbr
    | stepBranchSack ht hs hop hmu hpsi hsack hbr =>
      exact .stepBranchSack ht hs hop hmu hpsi hsack hbr
    | stepIncLoops ht hs hop hmu hpsi hloops hnext =>
      exact .stepIncLoops ht hs hop hmu hpsi hloops hnext
    | stepHalt ht hs hop hmu hpsi =>
      exact .stepHalt ht hs hop hmu hpsi

/-- Private helper summarizing the atomic graph edit performed by a `UGMStepAt`. -/
private inductive UGMEdit (V E S Q Γ : Type*)
  | moveMuPsi (tid : ℕ) (v v' : V) (s s' : S)
  | setSymPsi (tid : ℕ) (v : V) (γ : Γ) (s s' : S)
  | setSackPsi (tid : ℕ) (q : Q) (s s' : S)
  | setLoopsPsi (tid : ℕ) (n : ℕ) (s s' : S)
  | advPsi (tid : ℕ) (s s' : S)
  | dropPsi (tid : ℕ) (s : S)

private def UGMEdit.apply {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ] :
    UGMEdit V E S Q Γ → UGMGraph V E S Q Γ → UGMGraph V E S Q Γ
  | .moveMuPsi tid v v' s s', G => ugmAdvancePsi (ugmMoveMu G tid v v') tid s s'
  | .setSymPsi tid v γ s s', G =>
    ugmAdvancePsi (G.setVertexProp (.data v) .symbol (.sym γ)) tid s s'
  | .setSackPsi tid q s s', G =>
    ugmAdvancePsi (G.setVertexProp (.traverser tid) .sack (.state q)) tid s s'
  | .setLoopsPsi tid n s s', G =>
    ugmAdvancePsi (G.setVertexProp (.traverser tid) .loops (.natVal n)) tid s s'
  | .advPsi tid s s', G => ugmAdvancePsi G tid s s'
  | .dropPsi tid s, G => G.dropEdge (.psiEdge tid s)

private def UGMEdit.tidOf {V E S Q Γ : Type*} : UGMEdit V E S Q Γ → ℕ
  | .moveMuPsi tid _ _ _ _ => tid
  | .setSymPsi tid _ _ _ _ => tid
  | .setSackPsi tid _ _ _ => tid
  | .setLoopsPsi tid _ _ _ => tid
  | .advPsi tid _ _ => tid
  | .dropPsi tid _ => tid

private def UGMEdit.writesData {V E S Q Γ : Type*} : UGMEdit V E S Q Γ → Option V
  | .setSymPsi _ v _ _ _ => some v
  | _ => none

private theorem ugmEdit_comm {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ]
    (G : UGMGraph V E S Q Γ) {e₁ e₂ : UGMEdit V E S Q Γ}
    (htid : e₁.tidOf ≠ e₂.tidOf)
    (hdata : ∀ v₁ v₂, e₁.writesData = some v₁ → e₂.writesData = some v₂ → v₁ ≠ v₂) :
    e₂.apply (e₁.apply G) = e₁.apply (e₂.apply G) := by
  cases e₁ <;> cases e₂ <;>
    simp only [UGMEdit.apply, UGMEdit.tidOf, UGMEdit.writesData] at htid hdata ⊢
  all_goals
    try simp only [ugmAdvancePsi_setVertexProp, ugmMoveMu_setVertexProp,
      PropertyGraph.setVertexProp_dropEdge]
  · simp only [← ugmMoveMu_comm_ugmAdvancePsi]
    rw [ugmMoveMu_comm_ugmMoveMu _ htid, ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid, ← ugmMoveMu_comm_ugmAdvancePsi]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid, ← ugmMoveMu_comm_ugmAdvancePsi]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid, ← ugmMoveMu_comm_ugmAdvancePsi]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid, ← ugmMoveMu_comm_ugmAdvancePsi]
  · rw [ugmAdvancePsi_dropEdge_comm _ htid, ugmMoveMu_dropEdge_comm]
  · rw [← ugmMoveMu_comm_ugmAdvancePsi, ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp [hdata _ _ rfl rfl]))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_dropEdge_comm _ htid]
  · rw [← ugmMoveMu_comm_ugmAdvancePsi, ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp [htid]))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp [htid]))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_dropEdge_comm _ htid]
  · rw [← ugmMoveMu_comm_ugmAdvancePsi, ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp [htid]))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid,
      PropertyGraph.setVertexProp_comm _ _ _ (Or.inl (by simp [htid]))]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_dropEdge_comm _ htid]
  · rw [← ugmMoveMu_comm_ugmAdvancePsi, ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_comm_ugmAdvancePsi _ htid]
  · rw [ugmAdvancePsi_dropEdge_comm _ htid]
  · rw [← ugmMoveMu_dropEdge_comm, ← ugmAdvancePsi_dropEdge_comm _ htid.symm]
  · rw [← ugmAdvancePsi_dropEdge_comm _ htid.symm]
  · rw [← ugmAdvancePsi_dropEdge_comm _ htid.symm]
  · rw [← ugmAdvancePsi_dropEdge_comm _ htid.symm]
  · rw [← ugmAdvancePsi_dropEdge_comm _ htid.symm]
  · rw [PropertyGraph.dropEdge_comm]

private theorem ugmStepAt_exists_edit_preserved {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E]
    [DecidableEq S] [DecidableEq Q] [DecidableEq Γ]
    {G G' : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} (hstep : UGMStepAt G tid v G') :
    ∃ e : UGMEdit V E S Q Γ,
      e.tidOf = tid ∧
      (∀ w, e.writesData = some w → w = v) ∧
      G' = e.apply G ∧
      ∀ e₁ : UGMEdit V E S Q Γ, e₁.tidOf ≠ tid → e₁.writesData ≠ some v →
        UGMStepAt (e₁.apply G) tid v (e.apply (e₁.apply G)) := by
  have hpres : ∀ (e₁ : UGMEdit V E S Q Γ), e₁.tidOf ≠ tid → e₁.writesData ≠ some v →
      (∀ k, (e₁.apply G).vertexProp (.traverser tid) k = G.vertexProp (.traverser tid) k) ∧
      (∀ s k, (e₁.apply G).vertexProp (.step s) k = G.vertexProp (.step s) k) ∧
      ((e₁.apply G).vertexProp (.data v) .symbol = G.vertexProp (.data v) .symbol) ∧
      (∀ u, UGMEdge.muEdge tid u ∈ (e₁.apply G).edges ↔ UGMEdge.muEdge tid u ∈ G.edges) ∧
      (∀ s, UGMEdge.psiEdge tid s ∈ (e₁.apply G).edges ↔ UGMEdge.psiEdge tid s ∈ G.edges) ∧
      (∀ d, UGMEdge.dataEdge d ∈ (e₁.apply G).edges ↔ UGMEdge.dataEdge d ∈ G.edges) ∧
      (∀ d, (e₁.apply G).src (.dataEdge d) = G.src (.dataEdge d)) ∧
      (∀ d, (e₁.apply G).dst (.dataEdge d) = G.dst (.dataEdge d)) ∧
      (∀ s s', UGMEdge.nextStep s s' ∈ (e₁.apply G).edges ↔ UGMEdge.nextStep s s' ∈ G.edges) ∧
      (∀ s γ s',
        UGMEdge.branchSym s γ s' ∈ (e₁.apply G).edges ↔ UGMEdge.branchSym s γ s' ∈ G.edges) ∧
      (∀ s q s',
        UGMEdge.branchSack s q s' ∈ (e₁.apply G).edges ↔ UGMEdge.branchSack s q s' ∈ G.edges) := by
    intro e₁ htid hdata
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      cases e₁ <;> simp only [UGMEdit.tidOf] at htid
      all_goals simp [UGMEdit.apply, htid.symm]
    · intro s k
      cases e₁ <;> simp [UGMEdit.apply]
    · cases e₁ with
      | setSymPsi _ w _ _ _ =>
        simp only [UGMEdit.writesData] at hdata
        have hw : v ≠ w := fun h ↦ hdata (congrArg some h.symm)
        simp [UGMEdit.apply, hw]
      | _ => simp [UGMEdit.apply]
    · intro u
      cases e₁ <;> simp only [UGMEdit.tidOf] at htid
      all_goals simp [UGMEdit.apply, htid.symm]
    · intro s
      cases e₁ <;> simp only [UGMEdit.tidOf] at htid
      all_goals simp [UGMEdit.apply, htid.symm]
    · intro d; cases e₁ <;> simp [UGMEdit.apply]
    · intro d; cases e₁ <;> simp [UGMEdit.apply]
    · intro d; cases e₁ <;> simp [UGMEdit.apply]
    · intro s s'; cases e₁ <;> simp [UGMEdit.apply]
    · intro s γ s'; cases e₁ <;> simp [UGMEdit.apply]
    · intro s q s'; cases e₁ <;> simp [UGMEdit.apply]
  cases hstep with
  | stepOut ht hs hop hmu hpsi he hsrc hdst hnext =>
    refine ⟨.moveMuPsi tid v _ _ _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, _, hmuP, hpsiP, hdaP, hsrcP, hdstP, hnxP, _, _⟩ := hpres e₁ htid hdata
    exact .stepOut (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi) ((hdaP _).mpr he)
      (by rwa [hsrcP]) (by rwa [hdstP]) ((hnxP _ _).mpr hnext)
  | stepIn ht hs hop hmu hpsi he hsrc hdst hnext =>
    refine ⟨.moveMuPsi tid v _ _ _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, _, hmuP, hpsiP, hdaP, hsrcP, hdstP, hnxP, _, _⟩ := hpres e₁ htid hdata
    exact .stepIn (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi) ((hdaP _).mpr he)
      (by rwa [hsrcP]) (by rwa [hdstP]) ((hnxP _ _).mpr hnext)
  | stepProperty ht hs hop hmu hpsi hnext =>
    refine ⟨.setSymPsi tid v _ _ _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, _, hmuP, hpsiP, _, _, _, hnxP, _, _⟩ := hpres e₁ htid hdata
    exact .stepProperty (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi) ((hnxP _ _).mpr hnext)
  | stepWriteSack ht hs hop hmu hpsi hnext =>
    refine ⟨.setSackPsi tid _ _ _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, _, hmuP, hpsiP, _, _, _, hnxP, _, _⟩ := hpres e₁ htid hdata
    exact .stepWriteSack (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi) ((hnxP _ _).mpr hnext)
  | stepBranchSymbol ht hs hop hmu hpsi hsym hbr =>
    refine ⟨.advPsi tid _ _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, hdaS, hmuP, hpsiP, _, _, _, _, hbsP, _⟩ := hpres e₁ htid hdata
    exact .stepBranchSymbol (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi) (by rwa [hdaS]) ((hbsP _ _ _).mpr hbr)
  | stepBranchSack ht hs hop hmu hpsi hsack hbr =>
    refine ⟨.advPsi tid _ _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, _, hmuP, hpsiP, _, _, _, _, _, hbkP⟩ := hpres e₁ htid hdata
    exact .stepBranchSack (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi) (by rwa [htr]) ((hbkP _ _ _).mpr hbr)
  | stepIncLoops ht hs hop hmu hpsi hloops hnext =>
    refine ⟨.setLoopsPsi tid _ _ _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, _, hmuP, hpsiP, _, _, _, hnxP, _, _⟩ := hpres e₁ htid hdata
    exact .stepIncLoops (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi) (by rwa [htr]) ((hnxP _ _).mpr hnext)
  | stepHalt ht hs hop hmu hpsi =>
    refine ⟨.dropPsi tid _, rfl, by simp [UGMEdit.writesData], rfl, fun e₁ htid hdata ↦ ?_⟩
    obtain ⟨htr, hst, _, hmuP, hpsiP, _, _, _, _, _, _⟩ := hpres e₁ htid hdata
    exact .stepHalt (by rwa [htr]) (by rwa [hst]) (by rwa [hst])
      ((hmuP _).mpr hmu) ((hpsiP _).mpr hpsi)

/-- **Parallel Universal Gremlin Machine Diamond Commutation (`main.tex:638-649`)**:
On any shared `UGMGraph`, two concurrent Universal Gremlin Machine threads operating on distinct
traversers `tid₁ ≠ tid₂` at distinct data vertices `v₁ ≠ v₂` commute literally: there exists a
common successor graph `G₁₂` reachable in one `UGMStep` from both `G₁` (via `tid₂`) and `G₂`
(via `tid₁`). -/
theorem parallel_ugm_commute {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ]
    {G G₁ G₂ : UGMGraph V E S Q Γ} {tid₁ tid₂ : ℕ} {v₁ v₂ : V}
    (htid : tid₁ ≠ tid₂) (hv : v₁ ≠ v₂)
    (h₁ : UGMStepAt G tid₁ v₁ G₁) (h₂ : UGMStepAt G tid₂ v₂ G₂) :
    ∃ G₁₂, UGMStep G₁ tid₂ G₁₂ ∧ UGMStep G₂ tid₁ G₁₂ := by
  obtain ⟨e₁, htid₁, hw₁, rfl, hpres₁⟩ := ugmStepAt_exists_edit_preserved h₁
  obtain ⟨e₂, htid₂, hw₂, rfl, hpres₂⟩ := ugmStepAt_exists_edit_preserved h₂
  have hdata₁ : e₁.writesData ≠ some v₂ := fun heq ↦ hv (hw₁ v₂ heq).symm
  have hdata₂ : e₂.writesData ≠ some v₁ := fun heq ↦ hv.symm (hw₂ v₁ heq).symm
  have hstep₁₂ := hpres₂ e₁ (by rwa [htid₁]) hdata₁
  have hstep₂₁ := hpres₁ e₂ (by rw [htid₂]; exact htid.symm) hdata₂
  have hcomm : e₂.apply (e₁.apply G) = e₁.apply (e₂.apply G) :=
    ugmEdit_comm G (by rw [htid₁, htid₂]; exact htid) fun w₁ w₂ h1 h2 ↦ by
      rw [hw₁ w₁ h1, hw₂ w₂ h2]; exact hv
  exact ⟨e₂.apply (e₁.apply G),
    ugmStep_iff_exists_at.mpr ⟨v₂, hstep₁₂⟩,
    ugmStep_iff_exists_at.mpr ⟨v₁, hcomm.symm ▸ hstep₂₁⟩⟩

/-! ### Two Concurrent `G`-Encoded Turing Machines in One Shared `PropertyGraph` -/

/-- Micro-state `(pc, loops, cfg)` of a `G`-encoded 5-tuple Turing machine. -/
structure TM5MicroState (Q Γ : Type*) where
  /-- Program counter (`none` when halted). -/
  pc : Option (TM5StepNode Q Γ)
  /-- Completed `repeat` loop count. -/
  loops : ℕ
  /-- Underlying Turing machine configuration. -/
  cfg : TM5Cfg Q Γ

/-- Deterministic single UGM micro-step on `TM5MicroState` (returning `none` when halted). -/
@[expose] def tm5MicroStep {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (st : TM5MicroState Q Γ) : Option (TM5MicroState Q Γ) :=
  match st.pc with
  | none => none
  | some .readSack =>
    some { st with pc := some (if st.cfg.state ∈ M.halt then .haltNode else .readSym st.cfg.state) }
  | some .haltNode => some { st with pc := none }
  | some (.readSym q) =>
    if _ : q ∈ M.halt then none
    else some { st with pc := some (.doWrite q (st.cfg.tape st.cfg.head)) }
  | some (.doWrite q γ) =>
    if hq : q ∈ M.halt then none
    else some { st with
      pc := some (.doMove q γ)
      cfg := { st.cfg with tape := Function.update st.cfg.tape st.cfg.head (M.delta q hq γ).2.1 } }
  | some (.doMove q γ) =>
    if hq : q ∈ M.halt then none
    else some { st with
      pc := some (.doSack q γ)
      cfg := { st.cfg with head := moveHead st.cfg.head (M.delta q hq γ).2.2 } }
  | some (.doSack q γ) =>
    if hq : q ∈ M.halt then none
    else some { st with
      pc := some .doLoop
      cfg := { st.cfg with state := (M.delta q hq γ).1 } }
  | some .doLoop =>
    some { st with pc := some .readSack, loops := st.loops + 1 }

/-- Advance `st` by one micro-step if active, or remain stationary if already halted. -/
@[expose] def tm5MicroAdvance {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (st : TM5MicroState Q Γ) : TM5MicroState Q Γ :=
  (tm5MicroStep M st).getD st

private theorem tm5MicroAdvance_halted {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (loops : ℕ) (c : TM5Cfg Q Γ) :
    tm5MicroAdvance M ⟨none, loops, c⟩ = ⟨none, loops, c⟩ := rfl

private theorem tm5MicroAdvance_iter_halted {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (k loops : ℕ) (c : TM5Cfg Q Γ) :
    (tm5MicroAdvance M)^[k] ⟨none, loops, c⟩ = ⟨none, loops, c⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, tm5MicroAdvance_halted, ih]

private theorem tm5MicroAdvance_simulates_tm5 {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] {c₀ c_f : TM5Cfg Q Γ} {n : ℕ}
    (hrel : Relation.RelatesInSteps (fun a b ↦ b ∈ M.step a) c₀ c_f n)
    (hstop : M.step c_f = none) :
    ∀ k, 6 * n + 2 ≤ k →
      (tm5MicroAdvance M)^[k] ⟨some .readSack, 0, c₀⟩ = ⟨none, n, c_f⟩ := by
  suffices hgen : ∀ (m loops : ℕ) (c : TM5Cfg Q Γ),
      Relation.RelatesInSteps (fun a b ↦ b ∈ M.step a) c c_f m →
      ∀ k, 6 * m + 2 ≤ k →
        (tm5MicroAdvance M)^[k] ⟨some .readSack, loops, c⟩ = ⟨none, loops + m, c_f⟩ by
    simpa using hgen n 0 c₀ hrel
  intro m
  induction m with
  | zero =>
    intro loops c hrel k hk
    cases hrel
    have hq : c_f.state ∈ M.halt := M.mem_halt_of_step_eq_none hstop
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    rw [Function.iterate_add_apply]
    have h2 : (tm5MicroAdvance M)^[2] ⟨some .readSack, loops, c_f⟩ = ⟨none, loops, c_f⟩ := by
      simp [tm5MicroAdvance, tm5MicroStep, hq]
    rw [h2, tm5MicroAdvance_iter_halted, Nat.add_zero]
  | succ m ih =>
    intro loops c hrel k hk
    rw [relatesInSteps_succ_head_iff'] at hrel
    rcases hrel with ⟨c', hstep, hrest⟩
    have hst : M.step c = some c' := Option.mem_def.mp hstep
    have hq : c.state ∉ M.halt := M.not_mem_halt_of_step_eq_some hst
    have hc' : c' = ⟨(M.delta c.state hq (c.tape c.head)).1,
        moveHead c.head (M.delta c.state hq (c.tape c.head)).2.2,
        Function.update c.tape c.head (M.delta c.state hq (c.tape c.head)).2.1⟩ :=
      Option.some.inj (hst.symm.trans (M.step_of_not_mem_halt hq))
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 6 := ⟨k - 6, by omega⟩
    rw [Function.iterate_add_apply]
    have h6 : (tm5MicroAdvance M)^[6] ⟨some .readSack, loops, c⟩ =
        ⟨some .readSack, loops + 1, c'⟩ := by
      subst hc'
      simp [tm5MicroAdvance, tm5MicroStep, hq]
    rw [h6]
    have hres := ih (loops + 1) c' hrest r (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

/-- Co-locate two independent 5-tuple Turing machines `M₁` (traverser `tid₁`, program `pid₁`) and
`M₂` (traverser `tid₂`, program `pid₂`) inside a single shared `UGMGraph` (`main.tex:638-649`). -/
@[expose] def encodeTwoTM5InGraph {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ : ℕ)
    (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    UGMGraph (ℤ ⊕ ℤ) (ℤ ⊕ ℤ) (TM5StepNode Q₁ Γ₁ ⊕ TM5StepNode Q₂ Γ₂) (Q₁ ⊕ Q₂) (Γ₁ ⊕ Γ₂) where
  vertices := Set.univ
  edges := {e | match e with
    | .dataEdge _ => True
    | .nextStep s s' =>
      match s, s' with
      | .inl s₁, .inl s₁' => tm5NextStep s₁ s₁'
      | .inr s₂, .inr s₂' => tm5NextStep s₂ s₂'
      | _, _ => False
    | .branchSym s γ s' =>
      match s, γ, s' with
      | .inl s₁, .inl γ₁, .inl s₁' => tm5BranchSym M₁ s₁ γ₁ s₁'
      | .inr s₂, .inr γ₂, .inr s₂' => tm5BranchSym M₂ s₂ γ₂ s₂'
      | _, _, _ => False
    | .branchSack s q s' =>
      match s, q, s' with
      | .inl s₁, .inl q₁, .inl s₁' => tm5BranchSack M₁ s₁ q₁ s₁'
      | .inr s₂, .inr q₂, .inr s₂' => tm5BranchSack M₂ s₂ q₂ s₂'
      | _, _, _ => False
    | .muEdge tid d =>
      match d with
      | .inl i => tid = tid₁ ∧ i = st₁.cfg.head
      | .inr i => tid = tid₂ ∧ i = st₂.cfg.head
    | .psiEdge tid s =>
      match s with
      | .inl s₁ => tid = tid₁ ∧ st₁.pc = some s₁
      | .inr s₂ => tid = tid₂ ∧ st₂.pc = some s₂
    | .deltaEdge _ _ => False
    | .deltaLocEdge _ _ _ => False}
  src := ugmEdgeSrc id
  dst := ugmEdgeDst (Sum.map (· + 1) (· + 1))
  src_mem _ _ := trivial
  dst_mem _ _ := trivial
  prop x k :=
    match x with
    | .inr _ => none
    | .inl v =>
      match v with
      | .data d =>
        match d with
        | .inl i =>
          match k with
          | .label => some (.nodeLabel .data)
          | .symbol => some (.sym (.inl (st₁.cfg.tape i)))
          | _ => none
        | .inr i =>
          match k with
          | .label => some (.nodeLabel .data)
          | .symbol => some (.sym (.inr (st₂.cfg.tape i)))
          | _ => none
      | .step s =>
        match s with
        | .inl s₁ =>
          match k with
          | .label => some (.nodeLabel .step)
          | .op => some (.op (match tm5StepOp M₁ s₁ with
            | .opOut => .opOut
            | .opIn => .opIn
            | .opProperty γ => .opProperty (.inl γ)
            | .opWriteSack q => .opWriteSack (.inl q)
            | .opBranchSymbol => .opBranchSymbol
            | .opBranchSack => .opBranchSack
            | .opIncLoops => .opIncLoops
            | .opHalt => .opHalt))
          | _ => none
        | .inr s₂ =>
          match k with
          | .label => some (.nodeLabel .step)
          | .op => some (.op (match tm5StepOp M₂ s₂ with
            | .opOut => .opOut
            | .opIn => .opIn
            | .opProperty γ => .opProperty (.inr γ)
            | .opWriteSack q => .opWriteSack (.inr q)
            | .opBranchSymbol => .opBranchSymbol
            | .opBranchSack => .opBranchSack
            | .opIncLoops => .opIncLoops
            | .opHalt => .opHalt))
          | _ => none
      | .traverser tid =>
        if tid = tid₁ then
          match k with
          | .label => some (.nodeLabel .traverser)
          | .bulk => some (.bulkVal 1)
          | .sack => some (.state (.inl st₁.cfg.state))
          | .loops => some (.natVal st₁.loops)
          | .psiId => some (.natVal pid₁)
          | _ => none
        else if tid = tid₂ then
          match k with
          | .label => some (.nodeLabel .traverser)
          | .bulk => some (.bulkVal 1)
          | .sack => some (.state (.inr st₂.cfg.state))
          | .loops => some (.natVal st₂.loops)
          | .psiId => some (.natVal pid₂)
          | _ => none
        else none
      | .pathNode _ _ =>
        match k with
        | .label => some (.nodeLabel .pathEntry)
        | _ => none

/-- Run an arbitrary interleaving `sched : List Bool` (`false` = thread 1, `true` = thread 2)
on two co-located Turing machine micro-states. -/
@[expose] def runParallelSchedule {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (sched : List Bool) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    TM5MicroState Q₁ Γ₁ × TM5MicroState Q₂ Γ₂ :=
  sched.foldl
    (fun (s₁, s₂) b ↦ if b then (s₁, tm5MicroAdvance M₂ s₂) else (tm5MicroAdvance M₁ s₁, s₂))
    (st₁, st₂)

private theorem runParallelSchedule_eq_counts {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (sched : List Bool) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    runParallelSchedule M₁ M₂ sched st₁ st₂ =
      ((tm5MicroAdvance M₁)^[sched.count false] st₁,
        (tm5MicroAdvance M₂)^[sched.count true] st₂) := by
  induction sched generalizing st₁ st₂ with
  | nil => rfl
  | cons b tl ih =>
    cases b with
    | false =>
      change runParallelSchedule M₁ M₂ tl (tm5MicroAdvance M₁ st₁) st₂ = _
      rw [ih]
      simp [Function.iterate_succ_apply]
    | true =>
      change runParallelSchedule M₁ M₂ tl st₁ (tm5MicroAdvance M₂ st₂) = _
      rw [ih]
      simp [Function.iterate_succ_apply]

@[simp]
private theorem vertexProp_encodeTwoTM5_data_inl {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ : ℕ) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂)
    (i : ℤ) (k : UGMKey) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂).vertexProp (.data (.inl i)) k =
      match k with
      | .label => some (.nodeLabel .data)
      | .symbol => some (.sym (.inl (st₁.cfg.tape i)))
      | _ => none := rfl

@[simp]
private theorem vertexProp_encodeTwoTM5_step_inl {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ : ℕ) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂)
    (s₁ : TM5StepNode Q₁ Γ₁) (k : UGMKey) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂).vertexProp (.step (.inl s₁)) k =
      match k with
      | .label => some (.nodeLabel .step)
      | .op => some (.op (match tm5StepOp M₁ s₁ with
        | .opOut => .opOut
        | .opIn => .opIn
        | .opProperty γ => .opProperty (.inl γ)
        | .opWriteSack q => .opWriteSack (.inl q)
        | .opBranchSymbol => .opBranchSymbol
        | .opBranchSack => .opBranchSack
        | .opIncLoops => .opIncLoops
        | .opHalt => .opHalt))
      | _ => none := rfl

@[simp]
private theorem vertexProp_encodeTwoTM5_data_inr {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ : ℕ) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂)
    (i : ℤ) (k : UGMKey) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂).vertexProp (.data (.inr i)) k =
      match k with
      | .label => some (.nodeLabel .data)
      | .symbol => some (.sym (.inr (st₂.cfg.tape i)))
      | _ => none := rfl

@[simp]
private theorem vertexProp_encodeTwoTM5_step_inr {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ : ℕ) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂)
    (s₂ : TM5StepNode Q₂ Γ₂) (k : UGMKey) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂).vertexProp (.step (.inr s₂)) k =
      match k with
      | .label => some (.nodeLabel .step)
      | .op => some (.op (match tm5StepOp M₂ s₂ with
        | .opOut => .opOut
        | .opIn => .opIn
        | .opProperty γ => .opProperty (.inr γ)
        | .opWriteSack q => .opWriteSack (.inr q)
        | .opBranchSymbol => .opBranchSymbol
        | .opBranchSack => .opBranchSack
        | .opIncLoops => .opIncLoops
        | .opHalt => .opHalt))
      | _ => none := rfl

@[simp]
private theorem vertexProp_encodeTwoTM5_traverser {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ : ℕ) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂)
    (tid : ℕ) (k : UGMKey) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂).vertexProp (.traverser tid) k =
      if tid = tid₁ then
        match k with
        | .label => some (.nodeLabel .traverser)
        | .bulk => some (.bulkVal 1)
        | .sack => some (.state (.inl st₁.cfg.state))
        | .loops => some (.natVal st₁.loops)
        | .psiId => some (.natVal pid₁)
        | _ => none
      else if tid = tid₂ then
        match k with
        | .label => some (.nodeLabel .traverser)
        | .bulk => some (.bulkVal 1)
        | .sack => some (.state (.inr st₂.cfg.state))
        | .loops => some (.natVal st₂.loops)
        | .psiId => some (.natVal pid₂)
        | _ => none
      else none := rfl

private theorem encodeTwoTM5_advancePsi_left {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ)
    (s s' : TM5StepNode Q₁ Γ₁) (c : TM5Cfg Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    ugmAdvancePsi (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨some s, loops, c⟩ st₂)
      tid₁ (.inl s) (.inl s') =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨some s', loops, c⟩ st₂ := by
  ext x k
  · simp [encodeTwoTM5InGraph]
  · cases x with
    | psiEdge tid st =>
      cases st with
      | inl s₁ =>
        simp only [mem_edges_ugmAdvancePsi, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.psiEdge.injEq, Sum.inl.injEq, Option.some.injEq]
        aesop
      | inr s₂ =>
        simp only [mem_edges_ugmAdvancePsi, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.psiEdge.injEq, reduceCtorEq, and_false, false_or,
          not_false_eq_true, and_true]
    | _ =>
      simp only [mem_edges_ugmAdvancePsi, ne_eq, reduceCtorEq, false_or,
        not_false_eq_true, and_true]
      rfl
  · simp only [src_ugmAdvancePsi, encodeTwoTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp only [dst_ugmAdvancePsi, encodeTwoTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · rfl

private theorem encodeTwoTM5_dropPsi_left {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ)
    (s : TM5StepNode Q₁ Γ₁) (c : TM5Cfg Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨some s, loops, c⟩ st₂).dropEdge
      (.psiEdge tid₁ (.inl s)) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨none, loops, c⟩ st₂ := by
  ext x k
  · rfl
  · cases x with
    | psiEdge tid st =>
      cases st with
      | inl s₁ =>
        simp only [PropertyGraph.mem_edges_dropEdge, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.psiEdge.injEq, Sum.inl.injEq, Option.some.injEq, reduceCtorEq, and_false]
        aesop
      | inr s₂ =>
        simp only [PropertyGraph.mem_edges_dropEdge, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.psiEdge.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
    | _ =>
      simp only [PropertyGraph.mem_edges_dropEdge, ne_eq, reduceCtorEq,
        not_false_eq_true, and_true]
      rfl
  · rfl
  · rfl
  · rfl

private theorem encodeTwoTM5_moveMu_left {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ) (pc : Option (TM5StepNode Q₁ Γ₁))
    (c : TM5Cfg Q₁ Γ₁) (v' : ℤ) (st₂ : TM5MicroState Q₂ Γ₂) :
    ugmMoveMu (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨pc, loops, c⟩ st₂)
      tid₁ (.inl c.head) (.inl v') =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨pc, loops, { c with head := v' }⟩ st₂ := by
  ext x k
  · simp [encodeTwoTM5InGraph]
  · cases x with
    | muEdge tid d =>
      cases d with
      | inl i =>
        simp only [mem_edges_ugmMoveMu, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.muEdge.injEq, Sum.inl.injEq]
        aesop
      | inr i =>
        simp only [mem_edges_ugmMoveMu, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.muEdge.injEq, reduceCtorEq, and_false, false_or,
          not_false_eq_true, and_true]
    | _ =>
      simp only [mem_edges_ugmMoveMu, ne_eq, reduceCtorEq, false_or,
        not_false_eq_true, and_true]
      rfl
  · simp only [src_ugmMoveMu, encodeTwoTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp only [dst_ugmMoveMu, encodeTwoTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · rfl

private theorem encodeTwoTM5_setSymbol_left {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ) (pc : Option (TM5StepNode Q₁ Γ₁))
    (c : TM5Cfg Q₁ Γ₁) (γ' : Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨pc, loops, c⟩ st₂).setVertexProp
      (.data (.inl c.head)) .symbol (.sym (.inl γ')) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
      ⟨pc, loops, { c with tape := Function.update c.tape c.head γ' }⟩ st₂ := by
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inr e => rfl
    | inl v =>
      cases v with
      | data d =>
        cases d with
        | inl i =>
          cases k <;> simp [encodeTwoTM5InGraph, Function.update_apply]
          by_cases hi : i = c.head <;> simp [hi]
        | inr i => simp [encodeTwoTM5InGraph]
      | step _ | traverser _ | pathNode _ _ =>
        simp only [PropertyGraph.prop_inl_setVertexProp, reduceCtorEq, false_and, ↓reduceIte]
        rfl

private theorem encodeTwoTM5_setSack_left {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ) (pc : Option (TM5StepNode Q₁ Γ₁))
    (c : TM5Cfg Q₁ Γ₁) (q' : Q₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨pc, loops, c⟩ st₂).setVertexProp
      (.traverser tid₁) .sack (.state (.inl q')) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨pc, loops, { c with state := q' }⟩ st₂ := by
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inr e => rfl
    | inl v =>
      cases v with
      | traverser tid =>
        cases k <;> by_cases h1 : tid = tid₁ <;> simp [encodeTwoTM5InGraph, h1]
      | data _ | step _ | pathNode _ _ =>
        simp only [PropertyGraph.prop_inl_setVertexProp, reduceCtorEq, false_and, ↓reduceIte]
        rfl

private theorem encodeTwoTM5_setLoops_left {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops n : ℕ) (pc : Option (TM5StepNode Q₁ Γ₁))
    (c : TM5Cfg Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨pc, loops, c⟩ st₂).setVertexProp
      (.traverser tid₁) .loops (.natVal n) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ ⟨pc, n, c⟩ st₂ := by
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inr e => rfl
    | inl v =>
      cases v with
      | traverser tid =>
        cases k <;> by_cases h1 : tid = tid₁ <;> simp [encodeTwoTM5InGraph, h1]
      | data _ | step _ | pathNode _ _ =>
        simp only [PropertyGraph.prop_inl_setVertexProp, reduceCtorEq, false_and, ↓reduceIte]
        rfl

/-- Each active thread step in `runParallelSchedule` corresponds to a genuine `UGMStep` on the
shared co-located `PropertyGraph` (thread 1 case). -/
theorem ugmStep_twoTM5_left {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ : ℕ)
    {st₁ st₁' : TM5MicroState Q₁ Γ₁} (st₂ : TM5MicroState Q₂ Γ₂)
    (hstep : tm5MicroStep M₁ st₁ = some st₁') :
    UGMStep (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂) tid₁
      (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁' st₂) := by
  rcases st₁ with ⟨pc, loops, c⟩
  cases pc with
  | none => simp [tm5MicroStep] at hstep
  | some s =>
    cases s with
    | readSack =>
      simp only [tm5MicroStep, Option.some.injEq] at hstep
      subst hstep
      rw [← encodeTwoTM5_advancePsi_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops .readSack
        (if c.state ∈ M₁.halt then .haltNode else .readSym c.state) c st₂]
      apply UGMStep.stepBranchSack (v := .inl c.head) (q := .inl c.state) <;>
        first | exact tm5BranchSack_readSack M₁ c.state | simp | simp [encodeTwoTM5InGraph]
    | haltNode =>
      simp only [tm5MicroStep, Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_dropPsi_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops .haltNode c st₂]
      apply UGMStep.stepHalt (v := .inl c.head) <;> first | simp | simp [encodeTwoTM5InGraph]
    | readSym q =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops (.readSym q)
        (.doWrite q (c.tape c.head)) c st₂]
      apply UGMStep.stepBranchSymbol (v := .inl c.head) (γ := .inl (c.tape c.head)) <;>
        first | exact tm5BranchSym_readSym M₁ hq (c.tape c.head) | simp | simp [encodeTwoTM5InGraph]
    | doWrite q γ =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops
          (.doWrite q γ) (.doMove q γ) _ st₂,
        ← encodeTwoTM5_setSymbol_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops (some (.doWrite q γ))
          c (M₁.delta q hq γ).2.1 st₂]
      apply UGMStep.stepProperty
      · simp
      · simp
      · simp [hq]
      · simp [encodeTwoTM5InGraph]
      · simp [encodeTwoTM5InGraph]
      · exact tm5NextStep_doWrite q γ
    | doMove q γ =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops
          (.doMove q γ) (.doSack q γ) _ st₂,
        ← encodeTwoTM5_moveMu_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops (some (.doMove q γ))
          c (moveHead c.head (M₁.delta q hq γ).2.2) st₂]
      cases hdir : (M₁.delta q hq γ).2.2 with
      | left =>
        apply UGMStep.stepIn (e := .inl (c.head - 1))
        · simp
        · simp
        · simp [hq, hdir]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · exact tm5NextStep_doMove q γ
      | right =>
        apply UGMStep.stepOut (e := .inl c.head)
        · simp
        · simp
        · simp [hq, hdir]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · simp [encodeTwoTM5InGraph]
        · exact tm5NextStep_doMove q γ
    | doSack q γ =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops
          (.doSack q γ) .doLoop _ st₂,
        ← encodeTwoTM5_setSack_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops (some (.doSack q γ))
          c (M₁.delta q hq γ).1 st₂]
      apply UGMStep.stepWriteSack (v := .inl c.head)
      · simp
      · simp
      · simp [hq]
      · simp [encodeTwoTM5InGraph]
      · simp [encodeTwoTM5InGraph]
      · exact tm5NextStep_doSack q γ
    | doLoop =>
      simp only [tm5MicroStep, Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ (loops + 1)
          .doLoop .readSack c st₂,
        ← encodeTwoTM5_setLoops_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops (loops + 1)
          (some .doLoop) c st₂]
      apply UGMStep.stepIncLoops (v := .inl c.head) <;>
        first | exact tm5NextStep_doLoop | simp | simp [encodeTwoTM5InGraph]

private theorem encodeTwoTM5_advancePsi_right {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    {tid₁ pid₁ tid₂ pid₂ : ℕ} (loops : ℕ)
    (st₁ : TM5MicroState Q₁ Γ₁) (s s' : TM5StepNode Q₂ Γ₂) (c : TM5Cfg Q₂ Γ₂) :
    ugmAdvancePsi (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨some s, loops, c⟩)
      tid₂ (.inr s) (.inr s') =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨some s', loops, c⟩ := by
  ext x k
  · simp [encodeTwoTM5InGraph]
  · cases x with
    | psiEdge tid st =>
      cases st with
      | inl s₁ =>
        simp only [mem_edges_ugmAdvancePsi, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.psiEdge.injEq, reduceCtorEq, and_false, false_or,
          not_false_eq_true, and_true]
      | inr s₂ =>
        simp only [mem_edges_ugmAdvancePsi, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.psiEdge.injEq, Sum.inr.injEq, Option.some.injEq]
        aesop
    | _ =>
      simp only [mem_edges_ugmAdvancePsi, ne_eq, reduceCtorEq, false_or, not_false_eq_true,
        and_true]; rfl
  · simp only [src_ugmAdvancePsi, encodeTwoTM5InGraph]; split_ifs with h <;> [subst h; skip] <;> rfl
  · simp only [dst_ugmAdvancePsi, encodeTwoTM5InGraph]; split_ifs with h <;> [subst h; skip] <;> rfl
  · rfl

private theorem encodeTwoTM5_dropPsi_right {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ)
    (st₁ : TM5MicroState Q₁ Γ₁) (s : TM5StepNode Q₂ Γ₂) (c : TM5Cfg Q₂ Γ₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨some s, loops, c⟩).dropEdge
      (.psiEdge tid₂ (.inr s)) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨none, loops, c⟩ := by
  ext x k <;> try rfl
  cases x with
  | psiEdge tid st =>
    cases st with
    | inl s₁ =>
      simp only [PropertyGraph.mem_edges_dropEdge, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
        ne_eq, UGMEdge.psiEdge.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
    | inr s₂ =>
      simp only [PropertyGraph.mem_edges_dropEdge, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
        ne_eq, UGMEdge.psiEdge.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq, and_false]
      aesop
  | _ =>
    simp only [PropertyGraph.mem_edges_dropEdge, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    rfl

private theorem encodeTwoTM5_moveMu_right {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ) (st₁ : TM5MicroState Q₁ Γ₁)
    (pc : Option (TM5StepNode Q₂ Γ₂)) (c : TM5Cfg Q₂ Γ₂) (v' : ℤ) :
    ugmMoveMu (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨pc, loops, c⟩)
      tid₂ (.inr c.head) (.inr v') =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨pc, loops, { c with head := v' }⟩ := by
  ext x k
  · simp [encodeTwoTM5InGraph]
  · cases x with
    | muEdge tid d =>
      cases d with
      | inl i =>
        simp only [mem_edges_ugmMoveMu, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.muEdge.injEq, reduceCtorEq, and_false, false_or,
          not_false_eq_true, and_true]
      | inr i =>
        simp only [mem_edges_ugmMoveMu, encodeTwoTM5InGraph, Set.mem_ofPred_eq,
          ne_eq, UGMEdge.muEdge.injEq, Sum.inr.injEq]
        aesop
    | _ =>
      simp only [mem_edges_ugmMoveMu, ne_eq, reduceCtorEq, false_or, not_false_eq_true, and_true]
      rfl
  · simp only [src_ugmMoveMu, encodeTwoTM5InGraph]; split_ifs with h <;> [subst h; skip] <;> rfl
  · simp only [dst_ugmMoveMu, encodeTwoTM5InGraph]; split_ifs with h <;> [subst h; skip] <;> rfl
  · rfl

private theorem encodeTwoTM5_setSymbol_right {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    (tid₁ pid₁ tid₂ pid₂ loops : ℕ) (st₁ : TM5MicroState Q₁ Γ₁)
    (pc : Option (TM5StepNode Q₂ Γ₂)) (c : TM5Cfg Q₂ Γ₂) (γ' : Γ₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨pc, loops, c⟩).setVertexProp
      (.data (.inr c.head)) .symbol (.sym (.inr γ')) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁
      ⟨pc, loops, { c with tape := Function.update c.tape c.head γ' }⟩ := by
  ext x k <;> try rfl
  cases x with
  | inr _ => rfl
  | inl v =>
    cases v with
    | data d =>
      cases d with
      | inl _ => simp [encodeTwoTM5InGraph]
      | inr i =>
        cases k <;> simp [encodeTwoTM5InGraph, Function.update_apply]
        by_cases hi : i = c.head <;> simp [hi]
    | step _ | traverser _ | pathNode _ _ =>
      simp only [PropertyGraph.prop_inl_setVertexProp, reduceCtorEq, false_and, ↓reduceIte]; rfl

private theorem encodeTwoTM5_setSack_right {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    {tid₁ pid₁ tid₂ pid₂ : ℕ} (htid : tid₁ ≠ tid₂) (loops : ℕ)
    (st₁ : TM5MicroState Q₁ Γ₁) (pc : Option (TM5StepNode Q₂ Γ₂))
    (c : TM5Cfg Q₂ Γ₂) (q' : Q₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨pc, loops, c⟩).setVertexProp
      (.traverser tid₂) .sack (.state (.inr q')) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨pc, loops, { c with state := q' }⟩ := by
  ext x k <;> try rfl
  cases x with
  | inr _ => rfl
  | inl v =>
    cases v with
    | traverser tid =>
      cases k <;> by_cases h1 : tid = tid₁ <;> by_cases h2 : tid = tid₂ <;>
        simp [encodeTwoTM5InGraph, h1, h2, htid, htid.symm]
    | data _ | step _ | pathNode _ _ =>
      simp only [PropertyGraph.prop_inl_setVertexProp, reduceCtorEq, false_and, ↓reduceIte]; rfl

private theorem encodeTwoTM5_setLoops_right {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    {tid₁ pid₁ tid₂ pid₂ : ℕ} (htid : tid₁ ≠ tid₂) (loops n : ℕ)
    (st₁ : TM5MicroState Q₁ Γ₁) (pc : Option (TM5StepNode Q₂ Γ₂)) (c : TM5Cfg Q₂ Γ₂) :
    (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨pc, loops, c⟩).setVertexProp
      (.traverser tid₂) .loops (.natVal n) =
    encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ ⟨pc, n, c⟩ := by
  ext x k <;> try rfl
  cases x with
  | inr _ => rfl
  | inl v =>
    cases v with
    | traverser tid =>
      cases k <;> by_cases h1 : tid = tid₁ <;> by_cases h2 : tid = tid₂ <;>
        simp [encodeTwoTM5InGraph, h1, h2, htid, htid.symm]
    | data _ | step _ | pathNode _ _ =>
      simp only [PropertyGraph.prop_inl_setVertexProp, reduceCtorEq, false_and, ↓reduceIte]; rfl

/-- Each active thread step in `runParallelSchedule` corresponds to a genuine `UGMStep` on the
shared co-located `PropertyGraph` (thread 2 case). -/
theorem ugmStep_twoTM5_right {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    {tid₁ pid₁ tid₂ pid₂ : ℕ} (htid : tid₁ ≠ tid₂)
    (st₁ : TM5MicroState Q₁ Γ₁) {st₂ st₂' : TM5MicroState Q₂ Γ₂}
    (hstep : tm5MicroStep M₂ st₂ = some st₂') :
    UGMStep (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂) tid₂
      (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂') := by
  rcases st₂ with ⟨pc, loops, c⟩
  cases pc with
  | none => simp [tm5MicroStep] at hstep
  | some s =>
    cases s with
    | readSack =>
      simp only [tm5MicroStep, Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_right M₁ M₂ loops st₁ .readSack
        (if c.state ∈ M₂.halt then .haltNode else .readSym c.state) c]
      apply UGMStep.stepBranchSack (v := .inr c.head) (q := .inr c.state) <;>
        first | exact tm5BranchSack_readSack M₂ c.state | simp [htid.symm] |
          simp [encodeTwoTM5InGraph]
    | haltNode =>
      simp only [tm5MicroStep, Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_dropPsi_right M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops st₁ .haltNode c]
      apply UGMStep.stepHalt (v := .inr c.head) <;>
        first | simp [htid.symm] | simp [encodeTwoTM5InGraph]
    | readSym q =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_right M₁ M₂ loops st₁ (.readSym q)
        (.doWrite q (c.tape c.head)) c]
      apply UGMStep.stepBranchSymbol (v := .inr c.head) (γ := .inr (c.tape c.head)) <;>
        first | exact tm5BranchSym_readSym M₂ hq (c.tape c.head) | simp [htid.symm] |
          simp [encodeTwoTM5InGraph]
    | doWrite q γ =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_right M₁ M₂ loops st₁ (.doWrite q γ) (.doMove q γ) _,
        ← encodeTwoTM5_setSymbol_right M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops st₁
          (some (.doWrite q γ)) c (M₂.delta q hq γ).2.1]
      apply UGMStep.stepProperty <;>
        first | exact tm5NextStep_doWrite q γ | simp [htid.symm, hq] | simp [encodeTwoTM5InGraph]
    | doMove q γ =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_right M₁ M₂ loops st₁ (.doMove q γ) (.doSack q γ) _,
        ← encodeTwoTM5_moveMu_right M₁ M₂ tid₁ pid₁ tid₂ pid₂ loops st₁
          (some (.doMove q γ)) c (moveHead c.head (M₂.delta q hq γ).2.2)]
      cases hdir : (M₂.delta q hq γ).2.2 with
      | left =>
        apply UGMStep.stepIn (e := .inr (c.head - 1)) <;>
          first | exact tm5NextStep_doMove q γ | (simp [htid.symm]; done) |
            (simp [hq, hdir]; done) | simp [encodeTwoTM5InGraph]
      | right =>
        apply UGMStep.stepOut (e := .inr c.head) <;>
          first | exact tm5NextStep_doMove q γ | (simp [htid.symm]; done) |
            (simp [hq, hdir]; done) | simp [encodeTwoTM5InGraph]
    | doSack q γ =>
      simp only [tm5MicroStep] at hstep; split_ifs at hstep with hq
      simp only [Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_right M₁ M₂ loops st₁ (.doSack q γ) .doLoop _,
        ← encodeTwoTM5_setSack_right M₁ M₂ htid loops st₁ (some (.doSack q γ))
          c (M₂.delta q hq γ).1]
      apply UGMStep.stepWriteSack (v := .inr c.head) <;>
        first | exact tm5NextStep_doSack q γ | simp [htid.symm, hq] | simp [encodeTwoTM5InGraph]
    | doLoop =>
      simp only [tm5MicroStep, Option.some.injEq] at hstep; subst hstep
      rw [← encodeTwoTM5_advancePsi_right M₁ M₂ (loops + 1) st₁ .doLoop .readSack c,
        ← encodeTwoTM5_setLoops_right M₁ M₂ htid loops (loops + 1) st₁ (some .doLoop) c]
      apply UGMStep.stepIncLoops (v := .inr c.head) <;>
        first | exact tm5NextStep_doLoop | simp [htid.symm] | simp [encodeTwoTM5InGraph]

/-- Every interleaved schedule `runParallelSchedule` executes as a valid multi-step sequence of
atomic `UGMStep G tid₁ G' ∨ UGMStep G tid₂ G'` transitions on the shared `UGMGraph`. -/
theorem runParallelSchedule_ugmSteps {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    {tid₁ pid₁ tid₂ pid₂ : ℕ} (htid : tid₁ ≠ tid₂)
    (sched : List Bool) (st₁ : TM5MicroState Q₁ Γ₁) (st₂ : TM5MicroState Q₂ Γ₂) :
    let finalPair := runParallelSchedule M₁ M₂ sched st₁ st₂
    Relation.ReflTransGen
      (fun G G' ↦ UGMStep G tid₁ G' ∨ UGMStep G tid₂ G')
      (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁ st₂)
      (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ finalPair.1 finalPair.2) := by
  induction sched generalizing st₁ st₂ with
  | nil => exact Relation.ReflTransGen.refl
  | cons b tl ih =>
    cases b with
    | false =>
      change Relation.ReflTransGen _ _
        (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          (runParallelSchedule M₁ M₂ tl (tm5MicroAdvance M₁ st₁) st₂).1
          (runParallelSchedule M₁ M₂ tl (tm5MicroAdvance M₁ st₁) st₂).2)
      cases h : tm5MicroStep M₁ st₁ with
      | none =>
        have hadv : tm5MicroAdvance M₁ st₁ = st₁ := by simp [tm5MicroAdvance, h]
        rw [hadv]
        exact ih st₁ st₂
      | some st₁' =>
        have hadv : tm5MicroAdvance M₁ st₁ = st₁' := by simp [tm5MicroAdvance, h]
        rw [hadv]
        exact Relation.ReflTransGen.head
          (Or.inl (ugmStep_twoTM5_left M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₂ h))
          (ih st₁' st₂)
    | true =>
      change Relation.ReflTransGen _ _
        (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          (runParallelSchedule M₁ M₂ tl st₁ (tm5MicroAdvance M₂ st₂)).1
          (runParallelSchedule M₁ M₂ tl st₁ (tm5MicroAdvance M₂ st₂)).2)
      cases h : tm5MicroStep M₂ st₂ with
      | none =>
        have hadv : tm5MicroAdvance M₂ st₂ = st₂ := by simp [tm5MicroAdvance, h]
        rw [hadv]
        exact ih st₁ st₂
      | some st₂' =>
        have hadv : tm5MicroAdvance M₂ st₂ = st₂' := by simp [tm5MicroAdvance, h]
        rw [hadv]
        exact Relation.ReflTransGen.head
          (Or.inr (ugmStep_twoTM5_right M₁ M₂ htid st₁ h))
          (ih st₁ st₂')

/-- **Parallel `G`-Encoded Machines Schedule Invariance & `resultPsi` Separation
(`main.tex:638-649`)**:
When two Turing machines `M₁` (`tid₁`, `pid₁`) and `M₂` (`tid₂`, `pid₂`) with `tid₁ ≠ tid₂` and
`pid₁ ≠ pid₂` halt in `n₁` and `n₂` steps respectively, ANY interleaved schedule `sched : List Bool`
giving thread 1 at least `6 * n₁ + 2` turns and thread 2 at least `6 * n₂ + 2` turns reaches
via genuine interleaved `UGMStep` transitions the exact same final shared `PropertyGraph` `G_f`,
in which both traversers are halted and `resultPsi` unambiguously isolates `pid₁`'s halted
location `{Sum.inl c₁_f.head}` from `pid₂`'s halted location `{Sum.inr c₂_f.head}`. -/
theorem parallel_two_tm5_schedule_invariant {Q₁ Γ₁ Q₂ Γ₂ : Type*}
    [DecidableEq Q₁] [DecidableEq Γ₁] [DecidableEq Q₂] [DecidableEq Γ₂]
    (M₁ : TuringMachine5 Q₁ Γ₁) [DecidablePred (· ∈ M₁.halt)]
    (M₂ : TuringMachine5 Q₂ Γ₂) [DecidablePred (· ∈ M₂.halt)]
    {tid₁ pid₁ tid₂ pid₂ : ℕ} (htid : tid₁ ≠ tid₂) (hpid : pid₁ ≠ pid₂)
    {c₁₀ c₁_f : TM5Cfg Q₁ Γ₁} {c₂₀ c₂_f : TM5Cfg Q₂ Γ₂} {n₁ n₂ : ℕ}
    (h₁ : Relation.RelatesInSteps (fun a b ↦ b ∈ M₁.step a) c₁₀ c₁_f n₁)
    (hstop₁ : M₁.step c₁_f = none)
    (h₂ : Relation.RelatesInSteps (fun a b ↦ b ∈ M₂.step a) c₂₀ c₂_f n₂)
    (hstop₂ : M₂.step c₂_f = none)
    (sched : List Bool)
    (hk₁ : 6 * n₁ + 2 ≤ sched.count false) (hk₂ : 6 * n₂ + 2 ≤ sched.count true)
    (locs : Finset (ℤ ⊕ ℤ))
    (hloc₁ : Sum.inl c₁_f.head ∈ locs) (hloc₂ : Sum.inr c₂_f.head ∈ locs) :
    let st₁₀ : TM5MicroState Q₁ Γ₁ := ⟨some .readSack, 0, c₁₀⟩
    let st₂₀ : TM5MicroState Q₂ Γ₂ := ⟨some .readSack, 0, c₂₀⟩
    let finalPair := runParallelSchedule M₁ M₂ sched st₁₀ st₂₀
    let G₀ := encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ st₁₀ st₂₀
    let G_f := encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂ finalPair.1 finalPair.2
    finalPair = (⟨none, n₁, c₁_f⟩, ⟨none, n₂, c₂_f⟩) ∧
      UGMHalted G_f tid₁ ∧ UGMHalted G_f tid₂ ∧
      resultPsi G_f pid₁ {.traverser tid₁, .traverser tid₂} locs = {Sum.inl c₁_f.head} ∧
      resultPsi G_f pid₂ {.traverser tid₁, .traverser tid₂} locs = {Sum.inr c₂_f.head} ∧
      Relation.ReflTransGen (fun G G' ↦ UGMStep G tid₁ G' ∨ UGMStep G tid₂ G') G₀ G_f := by
  classical
  have hpair : runParallelSchedule M₁ M₂ sched
      ⟨some .readSack, 0, c₁₀⟩ ⟨some .readSack, 0, c₂₀⟩ =
      (⟨none, n₁, c₁_f⟩, ⟨none, n₂, c₂_f⟩) := by
    rw [runParallelSchedule_eq_counts,
      tm5MicroAdvance_simulates_tm5 M₁ h₁ hstop₁ _ hk₁,
      tm5MicroAdvance_simulates_tm5 M₂ h₂ hstop₂ _ hk₂]
  have hhalt₁ : UGMHalted (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
      ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩) tid₁ := by
    intro s; cases s <;> simp [encodeTwoTM5InGraph]
  have hhalt₂ : UGMHalted (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
      ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩) tid₂ := by
    intro s; cases s <;> simp [encodeTwoTM5InGraph]
  have hfilter₁ : (@Multiset.filter (ℤ ⊕ ℤ) (fun v ↦
      UGMEdge.muEdge tid₁ v ∈ (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).edges)
      (fun _ ↦ Classical.propDecidable _) locs.val) = {Sum.inl c₁_f.head} := by
    have hEq : (fun v ↦ UGMEdge.muEdge tid₁ v ∈ (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).edges) = (fun v ↦ v = Sum.inl c₁_f.head) := by
      funext v
      cases v <;> simp [encodeTwoTM5InGraph, htid]
    simp_rw [hEq]
    have hnd : locs.val.Nodup := locs.nodup
    exact Multiset.ext.mpr fun x ↦ by
      rw [Multiset.count_filter]
      by_cases hx : x = Sum.inl c₁_f.head
      · subst hx
        simp [Multiset.count_eq_one_of_mem hnd hloc₁]
      · simp [hx]
  have hfilter₂ : (@Multiset.filter (ℤ ⊕ ℤ) (fun v ↦
      UGMEdge.muEdge tid₂ v ∈ (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).edges)
      (fun _ ↦ Classical.propDecidable _) locs.val) = {Sum.inr c₂_f.head} := by
    have hEq : (fun v ↦ UGMEdge.muEdge tid₂ v ∈ (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).edges) = (fun v ↦ v = Sum.inr c₂_f.head) := by
      funext v
      cases v <;> simp [encodeTwoTM5InGraph, htid.symm]
    simp_rw [hEq]
    have hnd : locs.val.Nodup := locs.nodup
    exact Multiset.ext.mpr fun x ↦ by
      rw [Multiset.count_filter]
      by_cases hx : x = Sum.inr c₂_f.head
      · subst hx
        simp [Multiset.count_eq_one_of_mem hnd hloc₂]
      · simp [hx]
  have hneV : (UGMVertex.traverser tid₁ :
      UGMVertex (ℤ ⊕ ℤ) (TM5StepNode Q₁ Γ₁ ⊕ TM5StepNode Q₂ Γ₂)) ≠ .traverser tid₂ := by
    simp [htid]
  have hpairVal : (({UGMVertex.traverser tid₁, UGMVertex.traverser tid₂} :
      Finset (UGMVertex (ℤ ⊕ ℤ) (TM5StepNode Q₁ Γ₁ ⊕ TM5StepNode Q₂ Γ₂))).val) =
      UGMVertex.traverser tid₁ ::ₘ {UGMVertex.traverser tid₂} := by
    rw [Finset.insert_val_of_notMem (by simp [hneV])]; rfl
  refine ⟨hpair, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair]; exact hhalt₁
  · rw [hpair]; exact hhalt₂
  · rw [hpair]; dsimp only; unfold resultPsi
    rw [hpairVal, Multiset.cons_bind, Multiset.singleton_bind]
    have hc₁ : (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₁) .label =
          some (.nodeLabel .traverser) ∧
        (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₁) .psiId =
          some (.natVal pid₁) ∧
        UGMHalted (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩) tid₁ := ⟨by simp, by simp, hhalt₁⟩
    have hc₂ : ¬ ((encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₂) .label =
          some (.nodeLabel .traverser) ∧
        (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₂) .psiId =
          some (.natVal pid₁) ∧
        UGMHalted (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩) tid₂) := by
      rintro ⟨_, hp, _⟩; simp [htid.symm, hpid.symm] at hp
    simp only [hc₁, hc₂, ↓reduceIte, add_zero]; exact hfilter₁
  · rw [hpair]; dsimp only; unfold resultPsi
    rw [hpairVal, Multiset.cons_bind, Multiset.singleton_bind]
    have hc₁ : ¬ ((encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₁) .label =
          some (.nodeLabel .traverser) ∧
        (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₁) .psiId =
          some (.natVal pid₂) ∧
        UGMHalted (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩) tid₁) := by
      rintro ⟨_, hp, _⟩; simp [hpid] at hp
    have hc₂ : (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
        ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₂) .label =
          some (.nodeLabel .traverser) ∧
        (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩).vertexProp (.traverser tid₂) .psiId =
          some (.natVal pid₂) ∧
        UGMHalted (encodeTwoTM5InGraph M₁ M₂ tid₁ pid₁ tid₂ pid₂
          ⟨none, n₁, c₁_f⟩ ⟨none, n₂, c₂_f⟩) tid₂ :=
      ⟨by simp [htid.symm], by simp [htid.symm], hhalt₂⟩
    simp only [hc₁, hc₂, ↓reduceIte, zero_add]; exact hfilter₂
  · exact runParallelSchedule_ugmSteps M₁ M₂ (pid₁ := pid₁) (pid₂ := pid₂) htid sched
      ⟨some .readSack, 0, c₁₀⟩ ⟨some .readSack, 0, c₂₀⟩

/-- Concrete witness for Section 6.3 (`main.tex:640-646`): two concurrent `G`-encoded Busy Beaver
machines with traversal IDs `123` (`Ψ¹²³`) and `456` (`Ψ⁴⁵⁶`) under any interleaved schedule
giving each thread at least `80` turns produce unambiguously separated `resultPsi` outputs
`{Sum.inl 2}` and `{Sum.inr 2}`. -/
theorem parallel_busyBeaver3_witness (sched : List Bool)
    (hk₁ : 80 ≤ sched.count false) (hk₂ : 80 ≤ sched.count true) :
    let finalPair := runParallelSchedule busyBeaver3TM busyBeaver3TM sched
      ⟨some .readSack, 0, bb3InitCfg⟩ ⟨some .readSack, 0, bb3InitCfg⟩
    let G_f := encodeTwoTM5InGraph busyBeaver3TM busyBeaver3TM 1 123 2 456
      finalPair.1 finalPair.2
    resultPsi G_f 123 {.traverser 1, .traverser 2} {.inl 2, .inr 2} = {.inl 2} ∧
      resultPsi G_f 456 {.traverser 1, .traverser 2} {.inl 2, .inr 2} = {.inr 2} := by
  have hbb := busyBeaver3_gremlin_halts_in_13
  obtain ⟨g_f, hrelG, hstopG, hsimG, _, _⟩ := hbb
  have htm : Relation.RelatesInSteps (fun a b ↦ b ∈ busyBeaver3TM.step a)
      bb3InitCfg bb3FinalCfg 13 ∧ busyBeaver3TM.step bb3FinalCfg = none :=
    (gremlin_turing_complete busyBeaver3TM bb3InitCfg bb3FinalCfg 13).mp
      ⟨g_f, hrelG, hstopG, hsimG⟩
  have hpar := parallel_two_tm5_schedule_invariant busyBeaver3TM busyBeaver3TM
    (tid₁ := 1) (pid₁ := 123) (tid₂ := 2) (pid₂ := 456)
    (by decide) (by decide) htm.1 htm.2 htm.1 htm.2 sched hk₁ hk₂
    ({.inl 2, .inr 2} : Finset (ℤ ⊕ ℤ)) (by simp) (by simp)
  exact ⟨hpar.2.2.2.1, hpar.2.2.2.2.1⟩

/-- Explicit unconditional schedule witness showing that the hypotheses of
`parallel_busyBeaver3_witness` are jointly satisfiable on a concrete interleaved schedule. -/
example :
    let sched := List.replicate 80 false ++ List.replicate 80 true
    let finalPair := runParallelSchedule busyBeaver3TM busyBeaver3TM sched
      ⟨some .readSack, 0, bb3InitCfg⟩ ⟨some .readSack, 0, bb3InitCfg⟩
    let G_f := encodeTwoTM5InGraph busyBeaver3TM busyBeaver3TM 1 123 2 456
      finalPair.1 finalPair.2
    resultPsi G_f 123 {.traverser 1, .traverser 2} {.inl 2, .inr 2} = {.inl 2} ∧
      resultPsi G_f 456 {.traverser 1, .traverser 2} {.inl 2, .inr 2} = {.inr 2} :=
  parallel_busyBeaver3_witness (List.replicate 80 false ++ List.replicate 80 true)
    (by rw [List.count_append, List.count_replicate, List.count_replicate]; decide)
    (by rw [List.count_append, List.count_replicate, List.count_replicate]; decide)

/-- Non-degenerate joint-hypothesis witness for `parallel_ugm_commute`: two concurrent Busy
Beaver threads at distinct data vertices (`Sum.inl 1` and `Sum.inr 1`) simultaneously satisfy
`UGMStepAt` and commute to a common successor graph `G₁₂`. -/
theorem parallel_ugm_commute_witness :
    let c₀ : TM5Cfg BB3State Bool := ⟨.A, 1, fun _ ↦ false⟩
    let st₀ : TM5MicroState BB3State Bool := ⟨some .readSack, 0, c₀⟩
    let st₁ : TM5MicroState BB3State Bool := ⟨some (.readSym .A), 0, c₀⟩
    let G := encodeTwoTM5InGraph busyBeaver3TM busyBeaver3TM 1 123 2 456 st₀ st₀
    let G₁ := encodeTwoTM5InGraph busyBeaver3TM busyBeaver3TM 1 123 2 456 st₁ st₀
    let G₂ := encodeTwoTM5InGraph busyBeaver3TM busyBeaver3TM 1 123 2 456 st₀ st₁
    UGMStepAt G 1 (.inl 1) G₁ ∧ UGMStepAt G 2 (.inr 1) G₂ ∧
      ∃ G₁₂, UGMStep G₁ 2 G₁₂ ∧ UGMStep G₂ 1 G₁₂ := by
  intro c₀ st₀ st₁ G G₁ G₂
  have h₁ : UGMStepAt G 1 (.inl 1) G₁ := by
    dsimp only [G, G₁, st₀, st₁]
    rw [← encodeTwoTM5_advancePsi_left busyBeaver3TM busyBeaver3TM 1 123 2 456 0
      .readSack (.readSym .A) c₀ st₀]
    apply UGMStepAt.stepBranchSack (q := .inl .A)
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rfl
    · exact tm5BranchSack_readSack busyBeaver3TM .A
  have h₂ : UGMStepAt G 2 (.inr 1) G₂ := by
    dsimp only [G, G₂, st₀, st₁]
    rw [← encodeTwoTM5_advancePsi_right busyBeaver3TM busyBeaver3TM 0 st₀
      .readSack (.readSym .A) c₀]
    apply UGMStepAt.stepBranchSack (q := .inr .A)
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rfl
    · exact tm5BranchSack_readSack busyBeaver3TM .A
  exact ⟨h₁, h₂, parallel_ugm_commute (by decide) (by decide) h₁ h₂⟩

end ParallelUniversalMachines

end Papers.arxiv_1508_03843

end
