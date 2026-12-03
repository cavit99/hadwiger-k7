module

public import Paper2.ExtNT2016.PinwheelMinor
public import Paper2.ExtNT2016.FullCast
import Paper2.HandoffTunnel

/-! Cast transfer for a proper I-rerouting, as used in Norin–Thomas (9.7).
Keep the connected vane branch sets during the change of subdivision,
then recover a link by taking its first contact with the new rung. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

private theorem connected_subset_of_closed {X C : Set V}
    (hc : (G.induce X).Connected) (hmeet : (X ∩ C).Nonempty)
    (hclosed : ∀ ⦃x y⦄, x ∈ C → y ∈ X → G.Adj x y → y ∈ C) :
    X ⊆ C := by
  obtain ⟨x, hx, hxC⟩ := hmeet
  intro y hy
  have hw {a b : X} (p : (G.induce X).Walk a b) : a.val ∈ C → b.val ∈ C := by
    induction p with
    | nil => exact id
    | @cons a b d hab p ih =>
      exact fun ha => ih (hclosed ha b.property hab)
  obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact hw p hxC

private theorem component_closed {T : Set V} {C : ExteriorComponent G T}
    {x y : V} (hx : x ∈ componentVerts C) (hy : y ∉ T) (hxy : G.Adj x y) :
    y ∈ componentVerts C := by
  obtain ⟨x', hx', rfl⟩ := hx
  let y' : ↥Tᶜ := ⟨y, hy⟩
  exact ⟨y', C.mem_supp_of_adj_mem_supp hx' (show (delete G T).Adj x' y' from hxy), rfl⟩

/-- Attach the vertices in `A` to the connected exterior set `D`. -/
private def attachmentLink (G : SimpleGraph V) (D A : Set V) : G.Subgraph where
  verts := D ∪ A
  Adj u v := G.Adj u v ∧ ((u ∈ D ∧ v ∈ D ∪ A) ∨ (v ∈ D ∧ u ∈ D ∪ A))
  adj_sub h := h.1
  edge_vert h := h.2.elim (fun hu => Or.inl hu.1) And.right
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

private theorem attachmentLink_isLink {S : G.Subgraph} {Z D A : Set V}
    (hc : (G.induce D).Connected) (hD : Disjoint D (S.verts ∪ Z))
    (hA : A ⊆ S.verts ∪ Z) (hadj : ∀ x ∈ A, ∃ y ∈ D, G.Adj x y) :
    IsMouldLink S Z (attachmentLink G D A) := by
  let K := (⊤ : G.Subgraph).induce D
  refine Or.inr ⟨K, connected_induce_iff.mp hc, hD,
    ⟨subset_union_left, fun _ _ h => ⟨h.2.2, Or.inl ⟨h.1, Or.inl h.2.1⟩⟩⟩, ?_, ?_⟩
  · rintro u v ⟨h, (⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩)⟩
    · exact Or.inl ⟨hu, hv, h⟩
    · exact Or.inr (Or.inl ⟨hu, hA hv⟩)
    · exact Or.inl ⟨hu, hv, h⟩
    · exact Or.inr (Or.inr ⟨hv, hA hu⟩)
  · rintro u (hu | hu)
    · exact Or.inl hu
    · obtain ⟨v, hv, huv⟩ := hadj u hu
      exact Or.inr ⟨v, hv, huv, Or.inr ⟨hv, Or.inr hu⟩⟩

private theorem link_to_interior (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (houtside : Disjoint (range hubs) S.carrier.verts)
    {i : Fin 52} {X : Set V}
    (hc : (G.induce X).Connected) (hhub : Disjoint X (range hubs))
    (hsection : X ∩ S.carrier.verts ⊆ S.interior (markedRung i))
    (hmeet : (X ∩ S.carrier.verts).Nonempty)
    (a : Fin 2) (hspoke : ∃ y ∈ X, G.Adj (hubs a) y) :
    ∃ B : G.Subgraph, IsMouldLink S.carrier (range hubs) B ∧
      hubs a ∈ B.verts ∧ B.verts ⊆ X ∪ (S.carrier.verts ∪ range hubs) ∧
      ∃ x ∈ S.interior (markedRung i), x ∈ B.verts := by
  classical
  obtain ⟨y, hy, hadj⟩ := hspoke
  have hh : hubs a ∈ range hubs := ⟨a, rfl⟩
  by_cases hyS : y ∈ S.carrier.verts
  · refine ⟨G.subgraphOfAdj hadj, Or.inl ⟨hubs a, y, hadj, Or.inr hh, Or.inl hyS,
      fun h => disjoint_left.mp houtside hh (S.carrier.edge_vert h), rfl⟩, ?_, ?_, ?_⟩
    · simp [subgraphOfAdj_verts]
    · simp only [subgraphOfAdj_verts, insert_subset_iff, singleton_subset_iff]
      exact ⟨Or.inr (Or.inr hh), Or.inl hy⟩
    · exact ⟨y, hsection ⟨hy, hyS⟩, by simp [subgraphOfAdj_verts]⟩
  let T := Xᶜ ∪ (S.carrier.verts ∪ range hubs)
  have hyT : y ∉ T := fun h => h.elim (fun hy' => hy' hy)
    (fun h => h.elim hyS (disjoint_left.mp hhub hy))
  let C := (delete G T).connectedComponentMk ⟨y, hyT⟩
  let D := componentVerts C
  have hyD : y ∈ D := ⟨⟨y, hyT⟩, rfl, rfl⟩
  have hDT : D ⊆ Tᶜ := componentVerts_outside C
  have hDX : D ⊆ X := fun x hx => by
    by_contra hn
    exact hDT hx (Or.inl hn)
  have hDS : Disjoint D (S.carrier.verts ∪ range hubs) :=
    disjoint_left.mpr (fun _ hx hz => hDT hx (Or.inr hz))
  obtain ⟨x, hxD, z, hz, hzS, hxz⟩ :
      ∃ x ∈ D, ∃ z ∈ X, z ∈ S.carrier.verts ∧ G.Adj x z := by
    by_contra! noExit
    have hXD := connected_subset_of_closed hc ⟨y, hy, hyD⟩
      (fun u v hu hv huv => component_closed hu (by
        rintro (hvn | (hvS | hvZ))
        · exact hvn hv
        · exact noExit u hu v hv hvS huv
        · exact disjoint_left.mp hhub hv hvZ) huv)
    obtain ⟨z, hzX, hzS⟩ := hmeet
    exact hDT (hXD hzX) (Or.inr (Or.inl hzS))
  let A : Set V := {hubs a, z}
  have hAT : A ⊆ S.carrier.verts ∪ range hubs := by
    simp only [A, insert_subset_iff, singleton_subset_iff]
    exact ⟨Or.inr hh, Or.inl hzS⟩
  have ha (u : V) (hu : u ∈ A) : ∃ v ∈ D, G.Adj u v := by
    simp only [A, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨y, hyD, hadj⟩
    · exact ⟨x, hxD, hxz.symm⟩
  exact ⟨attachmentLink G D A, attachmentLink_isLink (componentVerts_connected C) hDS hAT ha,
    Or.inr (by simp [A]), union_subset (hDX.trans subset_union_left) (hAT.trans subset_union_right),
    z, hsection ⟨hz, hzS⟩, Or.inr (by simp [A])⟩

private structure VaneLinks (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (i : Fin 52) (X : Set V) where
  link : Fin 2 → G.Subgraph
  isLink : ∀ a, IsMouldLink S.carrier (range hubs) (link a)
  hub : ∀ a, hubs a ∈ (link a).verts
  verts_subset : ∀ a, (link a).verts ⊆ X ∪ (S.carrier.verts ∪ range hubs)
  attachment : ∀ a,
    (∃ x ∈ S.interior (markedRung i), x ∈ (link a).verts) ∨
    (S.vertex (markedRung i).start ∈ (link a).verts ∧
     S.vertex (markedRung i).finish ∈ (link a).verts ∧ ∀ b, link a = link b)

private theorem vaneLinks_exists (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (houtside : Disjoint (range hubs) S.carrier.verts)
    {i : Fin 52} {X : Set V}
    (hc : (G.induce X).Connected) (hhub : Disjoint X (range hubs))
    (hsection : X ∩ S.carrier.verts ⊆ S.interior (markedRung i))
    (hstart : ∃ x ∈ X, G.Adj (S.vertex (markedRung i).start) x)
    (hfinish : ∃ x ∈ X, G.Adj (S.vertex (markedRung i).finish) x)
    (hspoke : ∀ a, ∃ x ∈ X, G.Adj (hubs a) x) :
    Nonempty (VaneLinks S hubs i X) := by
  classical
  by_cases hmeet : (X ∩ S.carrier.verts).Nonempty
  · choose L hL hh hV hI using
      fun a => link_to_interior S hubs houtside hc hhub hsection hmeet a (hspoke a)
    exact ⟨⟨L, hL, hh, hV, fun a => Or.inl (hI a)⟩⟩
  · let start := S.vertex (markedRung i).start
    let finish := S.vertex (markedRung i).finish
    let A := range hubs ∪ {start, finish}
    have hXD : Disjoint X (S.carrier.verts ∪ range hubs) := by
      refine disjoint_left.mpr (fun x hx h => h.elim
        (fun hz => hmeet ⟨x, hx, hz⟩) (disjoint_left.mp hhub hx))
    have hAT : A ⊆ S.carrier.verts ∪ range hubs := by
      have h : ({start, finish} : Set V) ⊆ S.carrier.verts := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨branch_mem_carrier S _, branch_mem_carrier S _⟩
      exact union_subset subset_union_right (h.trans subset_union_left)
    have ha (u : V) (hu : u ∈ A) : ∃ v ∈ X, G.Adj u v := by
      rcases hu with ⟨a, rfl⟩ | hu
      · exact hspoke a
      · rcases (show u = start ∨ u = finish by simpa using hu) with rfl | rfl
        · exact hstart
        · exact hfinish
    refine ⟨⟨fun _ => attachmentLink G X A, fun _ => attachmentLink_isLink hc hXD hAT ha,
      fun a => Or.inr (Or.inl ⟨a, rfl⟩),
      fun _ => union_subset subset_union_left (hAT.trans subset_union_right),
      fun _ => Or.inr ⟨Or.inr (Or.inr (by simp [start])),
        Or.inr (Or.inr (by simp [finish])), fun _ => rfl⟩⟩⟩

/-- Disjoint connected vane sets meeting the ladder on their own rung
can be expressed as a feasible cast. Each vane touches both ends of the
rung and both hubs. -/
theorem feasible_of_connected_vanes (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (houtside : Disjoint (range hubs) S.carrier.verts)
    (X : Fin 52 → Set V) (hc : ∀ i, (G.induce (X i)).Connected)
    (hdisj : Pairwise (fun i j => Disjoint (X i) (X j)))
    (hhub : ∀ i, Disjoint (X i) (range hubs))
    (hsection : ∀ i, X i ∩ S.carrier.verts ⊆ S.interior (markedRung i))
    (hstart : ∀ i, ∃ x ∈ X i, G.Adj (S.vertex (markedRung i).start) x)
    (hfinish : ∀ i, ∃ x ∈ X i, G.Adj (S.vertex (markedRung i).finish) x)
    (hspoke : ∀ i a, ∃ x ∈ X i, G.Adj (hubs a) x) :
    Nonempty (FeasibleMould S hubs) := by
  let L (i : Fin 52) := Classical.choice (vaneLinks_exists S hubs houtside (hc i) (hhub i)
    (hsection i) (hstart i) (hfinish i) (hspoke i))
  refine ⟨⟨houtside, fun i => (L i).link, fun i => (L i).isLink, fun i => (L i).hub,
    ?_, fun i => (L i).attachment⟩⟩
  intro i j hij a b x hx
  obtain hi | hi := (L i).verts_subset a hx.1
  · obtain hj | hj := (L j).verts_subset b hx.2
    · exact (disjoint_left.mp (hdisj hij) hi hj).elim
    · exact hj
  · exact hi

private theorem both_marked_ends_on_segment (S : LadderSubdivision G) (i : Fin 52) (e : LadderEdge)
    (hs : S.vertex (markedRung i).start ∈ (S.path e).support)
    (ht : S.vertex (markedRung i).finish ∈ (S.path e).support) : e = markedRung i := by
  have branch_end {u : LadderVertex} (hu : S.vertex u ∈ (S.path e).support) :
      u = e.start ∨ u = e.finish := by
    by_contra! h
    exact S.avoidsBranches e _ hu (S.vertex.injective.ne h.1)
      (S.vertex.injective.ne h.2) ⟨u, rfl⟩
  have hs' := branch_end hs
  have ht' := branch_end ht
  cases e with
  | rim a j =>
    rcases hs' with hs' | hs' <;> rcases ht' with ht' | ht'
    all_goals
      have hs₀ : (0 : Fin 2) = a := congrArg Prod.fst hs'
      have ht₁ : (1 : Fin 2) = a := congrArg Prod.fst ht'
      exact (by decide : (0 : Fin 2) ≠ 1) (hs₀.trans ht₁.symm) |>.elim
  | rung j =>
    rcases hs' with hs' | hs'
    · have he := (congrArg Prod.snd hs').symm
      exact congrArg LadderEdge.rung he
    · exact ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst hs')).elim

private theorem vane_meets_proper_exterior_only_own_segment {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} {M : FeasibleMould S hubs} {i : Fin 52} (B : VaneBag M i)
    {C : Set V}
    (hclosed : ∀ ⦃x y⦄, x ∈ C → y ∉ S.carrier.verts ∪ range hubs → G.Adj x y → y ∈ C)
    (e : LadderEdge)
    (hproper : ∀ x ∈ S.carrier.verts, (∃ y ∈ C, G.Adj x y) → x ∈ (S.path e).support)
    (hmeet : (B.verts ∩ C).Nonempty) : e = markedRung i := by
  by_cases hBr : B.verts ⊆ C
  · exact both_marked_ends_on_segment S i e
      (hproper _ (branch_mem_carrier S _) (B.start.imp (fun _ h => ⟨hBr h.1, h.2⟩)))
      (hproper _ (branch_mem_carrier S _) (B.finish.imp (fun _ h => ⟨hBr h.1, h.2⟩)))
  · obtain ⟨x, hxC, y, hy, hyS, hxy⟩ :
        ∃ x ∈ C, ∃ y ∈ B.verts, y ∈ S.carrier.verts ∧ G.Adj x y := by
      by_contra! h
      apply hBr (connected_subset_of_closed B.connected hmeet (fun x y hx hy hxy => ?_))
      apply hclosed hx _ hxy
      rintro (hyS | hyZ)
      · exact h x hx y hy hyS hxy
      · exact disjoint_left.mp (vaneRegion_disjoint_hubs M i) (B.located hy) hyZ
    have hi : y ∈ S.interior (markedRung i) := by
      rcases B.located hy with hi | hi
      · exact hi
      · exact (hi.1 (Or.inl hyS)).elim
    have he := hproper y hyS ⟨x, hxC, hxy.symm⟩
    have hnot := S.avoidsBranches (markedRung i) y hi.1 hi.2.1 hi.2.2
    by_contra hne
    exact S.privateInteriors hne y he (fun he => hnot ⟨e.start, he.symm⟩)
      (fun he => hnot ⟨e.finish, he.symm⟩) hi.1 hi.2.1 hi.2.2

/-- The original cast transfers after changing one segment by a path
through a proper bridge. An empty exterior set covers a one-edge bridge.
Only the support conditions of an I-rerouting enter the transfer. -/
theorem feasible_of_proper_segment_replacement {S S' : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs) (e : LadderEdge) {C : Set V}
    (hvertex : S'.vertex = S.vertex)
    (hother : ∀ f ≠ e, ∀ x : V, x ∈ (S'.path f).support ↔ x ∈ (S.path f).support)
    (hnew : {x | x ∈ (S'.path e).support} ⊆ {x | x ∈ (S.path e).support} ∪ C)
    (hC : C ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hclosed : ∀ ⦃x y⦄, x ∈ C → y ∉ S.carrier.verts ∪ range hubs → G.Adj x y → y ∈ C)
    (hproper : ∀ x ∈ S.carrier.verts, (∃ y ∈ C, G.Adj x y) → x ∈ (S.path e).support) :
    Nonempty (FeasibleMould S' hubs) := by
  classical
  have hcarrier {x : V} (hx : x ∈ S'.carrier.verts) :
      ∃ f : LadderEdge, x ∈ (S'.path f).support := by
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp (by
      rwa [LadderSubdivision.carrier, Subgraph.verts_iSup] at hx)
    exact ⟨f, (S'.path f).mem_verts_toSubgraph.mp hf⟩
  have hstay (f : LadderEdge) {x : V} (hx : x ∈ (S'.path f).support) :
      x ∈ (S.path f).support ∨ (f = e ∧ x ∈ C) := by
    by_cases h : f = e
    · subst f
      exact (hnew hx).imp_right (fun hu => ⟨rfl, hu⟩)
    · exact Or.inl ((hother f h x).mp hx)
  have houtside : Disjoint (range hubs) S'.carrier.verts := by
    refine disjoint_left.mpr (fun x hx hz => ?_)
    obtain ⟨f, hf⟩ := hcarrier hz
    rcases hstay f hf with hs | ⟨_, hc⟩
    · exact disjoint_left.mp M.outside hx (segment_subset S f hs)
    · exact hC hc (Or.inr hx)
  let B (i : Fin 52) := Classical.choice (exists_vaneBag M i)
  refine feasible_of_connected_vanes S' hubs houtside (fun i => (B i).verts)
    (fun i => (B i).connected) ?_ ?_ ?_ ?_ ?_ (fun i => (B i).hub)
  · intro i j hij
    exact (vaneRegions_disjoint M hij).mono (B i).located (B j).located
  · exact fun i => (vaneRegion_disjoint_hubs M i).mono_left (B i).located
  · rintro i x ⟨hx, hxS⟩
    obtain ⟨f, hf⟩ := hcarrier hxS
    have hbranch : x ∉ range S.vertex := by
      rcases (B i).located hx with hi | hi
      · exact S.avoidsBranches (markedRung i) x hi.1 hi.2.1 hi.2.2
      · rintro ⟨u, rfl⟩
        exact hi.1 (Or.inl (branch_mem_carrier S u))
    have he : f = markedRung i := by
      rcases hstay f hf with h | ⟨rfl, h⟩
      · rcases (B i).located hx with hi | hi
        · by_contra hne
          exact S.privateInteriors hne x h (fun hh => hbranch ⟨f.start, hh.symm⟩)
            (fun hh => hbranch ⟨f.finish, hh.symm⟩) hi.1 hi.2.1 hi.2.2
        · exact (hi.1 (Or.inl (segment_subset S f h))).elim
      · exact vane_meets_proper_exterior_only_own_segment (B i) hclosed f hproper ⟨x, hx, h⟩
    subst f
    exact ⟨hf, fun h => hbranch ⟨_, hvertex ▸ h.symm⟩, fun h => hbranch ⟨_, hvertex ▸ h.symm⟩⟩
  · intro i
    rw [hvertex]
    exact (B i).start
  · intro i
    rw [hvertex]
    exact (B i).finish

private theorem exists_ladder_with_replacement (S : LadderSubdivision G) (e : LadderEdge)
    (q : G.Walk (S.vertex e.start) (S.vertex e.finish)) (hq : q.IsPath) {C : Set V}
    (hC : C ⊆ S.carrier.vertsᶜ)
    (hsupp : {x | x ∈ q.support} ⊆ {x | x ∈ (S.path e).support} ∪ C) :
    ∃ S' : LadderSubdivision G, S'.vertex = S.vertex ∧
      (∀ f ≠ e, (S'.path f).toSubgraph = (S.path f).toSubgraph) ∧
      (S'.path e).toSubgraph = q.toSubgraph := by
  classical
  let path (f : LadderEdge) : G.Walk (S.vertex f.start) (S.vertex f.finish) :=
    if h : f = e then h.symm ▸ q else S.path f
  have he : path e = q := dite_eq_left rfl
  have hother {f : LadderEdge} (hf : f ≠ e) : path f = S.path f := dite_eq_right hf
  have hsupport (f : LadderEdge) {x : V} (hx : x ∈ (path f).support) :
      x ∈ (S.path f).support ∨ (f = e ∧ x ∈ C) := by
    by_cases hf : f = e
    · subst f
      rw [he] at hx
      exact (hsupp hx).imp_right (fun hx => ⟨rfl, hx⟩)
    · rw [hother hf] at hx
      exact Or.inl hx
  let S' : LadderSubdivision G := {
    vertex := S.vertex
    path := path
    isPath := by
      intro f
      by_cases hf : f = e
      · subst f
        exact he.symm ▸ hq
      · exact (hother hf).symm ▸ S.isPath f
    avoidsBranches := by
      intro f x hx hs ht
      rcases hsupport f hx with hx | ⟨_, hx⟩
      · exact S.avoidsBranches f x hx hs ht
      · rintro ⟨u, rfl⟩
        exact hC hx (branch_mem_carrier S u)
    privateInteriors := by
      intro f g hne x hf hfs hft hg hgs hgt
      rcases hsupport f hf with hf | ⟨he, hf⟩
        <;> rcases hsupport g hg with hg | ⟨he', hg⟩
      · exact S.privateInteriors hne x hf hfs hft hg hgs hgt
      · exact hC hg (segment_subset S f hf)
      · exact hC hf (segment_subset S g hg)
      · exact hne (he.trans he'.symm)
  }
  exact ⟨S', rfl, fun f hf => congrArg Walk.toSubgraph (hother hf), congrArg Walk.toSubgraph he⟩

/-- Replace a subpath of a segment by an exterior bypass. The segment
keeps its existing prefix and suffix, and the new subdivision admits a
feasible cast. -/
theorem exists_feasible_proper_reroute {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (e : LadderEdge) {x y : V} (hne : x ≠ y)
    (before : G.Walk (S.vertex e.start) x) (middle bypass : G.Walk x y)
    (after : G.Walk y (S.vertex e.finish))
    (hpath : S.path e = (before.append middle).append after)
    (hbypass : bypass.IsPath)
    {C : Set V} (hC : C ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hoff : ∀ z ∈ bypass.support, z ≠ x → z ≠ y → z ∈ C)
    (hclosed : ∀ ⦃u v⦄, u ∈ C → v ∉ S.carrier.verts ∪ range hubs → G.Adj u v → v ∈ C)
    (hproper : ∀ u ∈ S.carrier.verts, (∃ v ∈ C, G.Adj u v) → u ∈ (S.path e).support) :
    ∃ S' : LadderSubdivision G, S'.vertex = S.vertex ∧
      (∀ f ≠ e, (S'.path f).toSubgraph = (S.path f).toSubgraph) ∧
      (S'.path e).toSubgraph = ((before.append bypass).append after).toSubgraph ∧
      Nonempty (FeasibleMould S' hubs) := by
  have hold : ((before.append middle).append after).IsPath := hpath ▸ S.isPath e
  have hprefix := hold.of_append_left
  have hbefore (z : V) (hz : z ∈ before.support) : z ∈ (S.path e).support := by
    rw [hpath]
    exact (Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz)))
  have hafter (z : V) (hz : z ∈ after.support) : z ∈ (S.path e).support := by
    rw [hpath]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hd (z : V) (h₀ : z ∈ before.support) (h₁ : z ∈ after.support) : False := by
    by_cases hzy : z = y
    · subst z
      exact (hprefix.ne_of_mem_support_of_append hne.symm h₀ middle.end_mem_support) rfl
    · exact (hold.ne_of_mem_support_of_append hzy
        ((Walk.mem_support_append_iff _ _).mpr (Or.inl h₀)) h₁) rfl
  have hq : (Handoff.archRail before bypass after).IsPath := by
    refine Handoff.archRail_isPath hprefix.of_append_left hbypass hold.of_append_right ?_ ?_ hd
    · intro z hz hb
      by_contra hn
      have hn' : z ≠ y := fun h => hd z hz (h ▸ after.start_mem_support)
      exact hC (hoff z hb hn hn') (Or.inl (segment_subset S e (hbefore z hz)))
    · intro z hb hz
      by_contra hn
      have hn' : z ≠ x := fun h => hd z (h ▸ before.end_mem_support) hz
      exact hC (hoff z hb hn' hn) (Or.inl (segment_subset S e (hafter z hz)))
  have hsupp : {z | z ∈ (Handoff.archRail before bypass after).support} ⊆
      {z | z ∈ (S.path e).support} ∪ C := by
    intro z hz
    change z ∈ ((before.append bypass).append after).support at hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · rcases (Walk.mem_support_append_iff _ _).mp h with hb | hb
      · exact Or.inl (hbefore z hb)
      · by_cases hx : z = x
        · exact Or.inl (hbefore z (hx ▸ before.end_mem_support))
        · by_cases hy : z = y
          · exact Or.inl (hafter z (hy ▸ after.start_mem_support))
          · exact Or.inr (hoff z hb hx hy)
    · exact Or.inl (hafter z h)
  obtain ⟨S', hv, ho, hn⟩ := exists_ladder_with_replacement S e _ hq
    (fun _ hz h => hC hz (Or.inl h)) hsupp
  have supports_eq {u v a b : V} {p : G.Walk u v} {q : G.Walk a b}
      (h : p.toSubgraph = q.toSubgraph) (z : V) : z ∈ p.support ↔ z ∈ q.support := by
    rw [← p.mem_verts_toSubgraph, ← q.mem_verts_toSubgraph, h]
  exact ⟨S', hv, ho, hn, feasible_of_proper_segment_replacement M e hv
    (fun f hf => supports_eq (ho f hf))
    (fun z hz => hsupp ((supports_eq hn z).mp hz)) hC hclosed hproper⟩

end Paper2.ExtNT2016
