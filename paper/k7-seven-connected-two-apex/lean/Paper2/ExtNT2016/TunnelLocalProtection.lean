module

public import Paper2.ExtNT2016.LocalVaneProtection

/-! Connected vane bags suffice for further rerouting at a local
star even after some marks have been discarded. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
  {kept : Set (Fin 52)}

private theorem connected_bag_subset {X Y : Set V} (hX : (G.induce X).Connected)
    (hmeet : (X ∩ Y).Nonempty)
    (hclosed : ∀ ⦃x y⦄, x ∈ Y → y ∈ X → G.Adj x y → y ∈ Y) : X ⊆ Y := by
  obtain ⟨x, hx, hxY⟩ := hmeet
  intro y hy
  have step {a b : X} (p : (G.induce X).Walk a b) : a.val ∈ Y → b.val ∈ Y := by
    induction p with
    | nil => exact id
    | @cons a b d hab p ih => exact fun ha => ih (hclosed ha b.property hab)
  obtain ⟨p⟩ := hX.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact step p hxY

private theorem component_neighbor {Z : Set V} {C : ExteriorComponent G Z}
    {x y : V} (hx : x ∈ componentVerts C) (hy : y ∉ Z) (hxy : G.Adj x y) :
    y ∈ componentVerts C := by
  obtain ⟨x', hx', rfl⟩ := hx
  let y' : ↥Zᶜ := ⟨y, hy⟩
  exact ⟨y', C.mem_supp_of_adj_mem_supp hx' (show (delete G Z).Adj x' y' from hxy), rfl⟩

/-- A nonincident retained vane bag avoids the exterior components
whose feet belong to the specified star. -/
theorem RetainedVanes.disjoint_localExterior (B : RetainedVanes S hubs kept) (v : LadderVertex)
    (i : kept) (hi : ¬ (markedRung i.val).incidentTo v) :
    Disjoint (B.verts i) (localExterior S hubs v) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨C, hC, hstar⟩
  have hOff (y : V) (hy : y ∈ B.verts i) (hyS : y ∈ S.carrier.verts) :
      y ∉ starVertices S v := by
    rintro ⟨f, hf, hyf⟩
    have h := B.located i ⟨hy, hyS⟩
    have hb := S.avoidsBranches _ _ h.1 h.2.1 h.2.2
    have hn : markedRung i.val ≠ f := fun he => hi (he.symm ▸ hf)
    exact S.privateInteriors hn y h.1 h.2.1 h.2.2 hyf
      (fun he => hb ⟨f.start, he.symm⟩) (fun he => hb ⟨f.finish, he.symm⟩)
  have hsub : B.verts i ⊆ componentVerts C := by
    apply connected_bag_subset (B.connected i) ⟨x, hx, hC⟩
    intro a y ha hy hay
    by_cases hyS : y ∈ S.carrier.verts
    · exact (hOff y hy hyS (hstar ⟨hyS, a, ha, hay.symm⟩)).elim
    · exact component_neighbor ha (fun h => h.elim hyS (Set.disjoint_left.mp (B.avoidsHubs i) hy)) hay
  obtain ⟨a, ha, hStart⟩ := B.start i
  obtain ⟨b, hb, hFinish⟩ := B.finish i
  obtain ⟨e, he, heStart⟩ := hstar ⟨branch_mem_carrier S _, a, hsub ha, hStart⟩
  obtain ⟨f, hf, hfFinish⟩ := hstar ⟨branch_mem_carrier S _, b, hsub hb, hFinish⟩
  exact LadderEdge.not_between_neighbours hi
    ⟨⟨e, he, (branch_on_edge S _ _).mp heStart⟩,
      ⟨f, hf, (branch_on_edge S _ _).mp hfFinish⟩⟩

/-- Rerouting in the original star and its local exterior preserves
an arbitrary collection of retained nonincident vanes. -/
def RetainedVanes.transport_nonincident_after_local_rerouting (B : RetainedVanes S hubs kept)
    (v : LadderVertex) (hkept : kept ⊆ nonincidentMarks v) (S' : LadderSubdivision G)
    (hvertices : ∀ w, w ≠ v → S'.vertex w = S.vertex w)
    (hsegments : ∀ e, ¬ e.incidentTo v → segmentVerts S' e = segmentVerts S e)
    (hnew : S'.carrier.verts ⊆ S.carrier.verts ∪ localExterior S hubs v) :
    RetainedVanes S' hubs kept := by
  have hout : Disjoint (range hubs) S'.carrier.verts := by
    apply Set.disjoint_left.mpr
    intro x hx hS'
    rcases hnew hS' with he | ⟨C, hC, _⟩
    · exact Set.disjoint_left.mp B.outside hx he
    · exact componentVerts_outside C hC (Or.inr hx)
  have hstart (i : kept) :
      S'.vertex (markedRung i.val).start = S.vertex (markedRung i.val).start :=
    hvertices _ (fun he => hkept i.property (Or.inl he.symm))
  have hfinish (i : kept) :
      S'.vertex (markedRung i.val).finish = S.vertex (markedRung i.val).finish :=
    hvertices _ (fun he => hkept i.property (Or.inr he.symm))
  refine B.transport hout hstart hfinish ?_ ?_
  · rintro i x ⟨hx, hs, ht⟩
    have hmem : x ∈ segmentVerts S' (markedRung i.val) :=
      (hsegments _ (hkept i.property)).symm ▸ (show x ∈ segmentVerts S (markedRung i.val) from hx)
    exact ⟨hmem, (hstart i).symm ▸ hs, (hfinish i).symm ▸ ht⟩
  · rintro i x ⟨hx, hS'⟩
    exact (hnew hS').resolve_right
      (Set.disjoint_left.mp (B.disjoint_localExterior v i (hkept i.property)) hx)

/-- Discard only the incident marks from an arbitrary retained set
before rerouting the local star. -/
def RetainedVanes.transport_after_local_rerouting (B : RetainedVanes S hubs kept)
    (v : LadderVertex) (S' : LadderSubdivision G)
    (hvertices : ∀ w, w ≠ v → S'.vertex w = S.vertex w)
    (hsegments : ∀ e, ¬ e.incidentTo v → segmentVerts S' e = segmentVerts S e)
    (hnew : S'.carrier.verts ⊆ S.carrier.verts ∪ localExterior S hubs v) :
    RetainedVanes S' hubs (kept ∩ nonincidentMarks v) :=
  (B.restrict (remaining := kept ∩ nonincidentMarks v) inter_subset_left)
    |>.transport_nonincident_after_local_rerouting v inter_subset_right S' hvertices hsegments hnew

end Paper2.ExtNT2016
