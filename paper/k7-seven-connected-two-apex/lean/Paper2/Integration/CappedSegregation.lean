module

public import Paper2.Integration.Arrangements
public import Paper2.Surfaces.GeneralVortexCut
public import GraphMinor.GM10.TangleLemmas
public import Paper2.Surfaces.RobustMesh

@[expose] public section

namespace Paper2.Integration.CappedArrangement

open GraphMinor GM10 GM17 Surface Set SimpleGraph Surfaces

variable {V : Type} [Finite V] {G : SimpleGraph V} {η T} (A : CappedArrangement G η T)

attribute [local instance] CappedArrangement.topology

/-- The extra empty-boundary society is active exactly in the absence of
cuffs. All geometric parts of the portrayal are active. -/
abbrev ActivePart :=
  {i : Option (ExtDT2014.PortrayalPart A.portrayal) //
    (∃ j, i = some j) ∨ cuffs A.portrayal.S = ∅}

def ordinaryParts : Set A.ActivePart :=
  range fun c : ExtDT2014.InternalPortrayalCell A.portrayal => ⟨some (.inl c), Or.inl ⟨_, rfl⟩⟩

private theorem active_of_vertex {i : Option (ExtDT2014.PortrayalPart A.portrayal)} {x : V}
    (h : x ∈ (A.segregation.graph i).vertexSet) :
    (∃ j, i = some j) ∨ cuffs A.portrayal.S = ∅ := by
  cases i with
  | some j => exact Or.inl ⟨j, rfl⟩
  | none =>
    right
    by_contra hc
    rw [A.segregation.inactive_empty hc] at h
    exact h

private theorem skeletonAdj {i : Option (ExtDT2014.PortrayalPart A.portrayal)} {x y : V}
    (h : (A.segregation.graph i).skeleton.Adj x y) : G.Adj x y := by
  obtain ⟨hne, e, hx, hy⟩ := h
  have hLe := A.segregation.graph_le i
  have he := (A.segregation.graph i).edge_mem_of_inc hx
  have hx' : (Graph.ofSimpleGraph G).Inc e x := ((inc_iff_of_le hLe he).mp hx).1
  have hy' : (Graph.ofSimpleGraph G).Inc e y := ((inc_iff_of_le hLe he).mp hy).1
  obtain ⟨z, hz⟩ := hx'
  exact (Graph.ofSimpleGraph_adj_iff x y).mp
    ⟨e, (hy'.eq_or_eq_of_isLink hz).resolve_left hne.symm ▸ hz⟩

private theorem edge_mem_of_adj {i : Option (ExtDT2014.PortrayalPart A.portrayal)} {x y : V}
    (h : (A.segregation.graph i).skeleton.Adj x y) :
    s(x,y) ∈ (A.segregation.graph i).edgeSet := by
  obtain ⟨hne, e, hx, hy⟩ := h
  have hLe := A.segregation.graph_le i
  have he := (A.segregation.graph i).edge_mem_of_inc hx
  have hx' : (Graph.ofSimpleGraph G).Inc e x := ((inc_iff_of_le hLe he).mp hx).1
  have hy' : (Graph.ofSimpleGraph G).Inc e y := ((inc_iff_of_le hLe he).mp hy).1
  obtain ⟨z, hz⟩ := hx'
  have hlink : (Graph.ofSimpleGraph G).IsLink e x y :=
    (hy'.eq_or_eq_of_isLink hz).resolve_left hne.symm ▸ hz
  exact ((Graph.ofSimpleGraph_isLink G e x y).mp hlink).1 ▸ he

/-- The portrayed societies as simple subgraphs of the original host. -/
def apexSegregation : ApexSegregation G A.apices A.ActivePart where
  society i :=
    { verts := (A.segregation.graph i.val).vertexSet
      Adj := (A.segregation.graph i.val).skeleton.Adj
      adj_sub := by intro _ _ h; exact skeletonAdj A h
      edge_vert := fun ⟨_, _, hx, _⟩ => (A.segregation.graph _).vertex_mem_of_inc hx
      symm := (A.segregation.graph i.val).skeleton.symm }
  boundary i := ExtDT2014.linkedPartBoundary A.portrayal i.val
  boundary_subset i := A.segregation.boundary_subset i.val
  verts_outside i := by
    refine disjoint_left.mpr fun x hx ha => ?_
    exact ((A.segregation.graph_le i.val).vertexSet_subset hx).2 ha
  cover := by
    intro x y hx hy hAdj
    let H := (asHypergraph G).deleteVertices A.apices
    have hlink := (Graph.ofSimpleGraph_isLink G s(x,y) x y).mpr ⟨rfl, hAdj⟩
    have hx' : H.Inc s(x,y) x := ⟨hlink.inc_left, fun z hz hzi =>
      (hzi.eq_or_eq_of_isLink hlink).elim (fun he => hx (he ▸ hz)) (fun he => hy (he ▸ hz))⟩
    have hy' : H.Inc s(x,y) y := ⟨hlink.inc_right, hx'.2⟩
    obtain ⟨i, hi⟩ := A.segregation.covers_edges _ (H.edge_mem_of_inc hx')
    have hx'' := (inc_iff_of_le (A.segregation.graph_le i) hi).mpr hx'
    have hy'' := (inc_iff_of_le (A.segregation.graph_le i) hi).mpr hy'
    refine ⟨⟨i, A.active_of_vertex ((A.segregation.graph i).vertex_mem_of_inc hx'')⟩,
      hAdj.ne, s(x,y), hx'', hy''⟩
  shared := by
    intro i j hne
    exact (A.segregation.shared_vertices i.val j.val (fun h => hne (Subtype.ext h))).trans
      inter_subset_left
  unique := by
    intro i j x y hi hj
    by_contra hne
    exact disjoint_left.mp (A.segregation.edges_disjoint (fun h => hne (Subtype.ext h)))
      (A.edge_mem_of_adj hi) (A.edge_mem_of_adj hj)

theorem apexSegregation_covers_vertices :
    ∀ x ∉ A.apices, ∃ i, x ∈ (A.apexSegregation.society i).verts := by
  intro x hx
  obtain ⟨i, hi⟩ := A.segregation.covers_vertices x ⟨mem_univ _, hx⟩
  exact ⟨⟨i, A.active_of_vertex hi⟩, hi⟩

/-- An isolated ambient vertex cannot enter a connected local bag
whose root belongs to the society. -/
theorem ordinaryParts_linked (i : A.ActivePart) (hi : i ∈ A.ordinaryParts) :
    (A.apexSegregation.society i).coe.Connected ∧
      ∃ M : MinorModel (⊤ : SimpleGraph (A.apexSegregation.boundary i))
          (A.apexSegregation.society i).coe,
        ∀ x : A.apexSegregation.boundary i,
          (⟨x.val, A.apexSegregation.boundary_subset i x.property⟩ :
            (A.apexSegregation.society i).verts) ∈ M.bag x := by
  obtain ⟨c, rfl⟩ := hi
  obtain ⟨_, _, hconn, ⟨M, hroot⟩, _⟩ := A.segregation.ordinary c
  let H := A.segregation.graph (some (.inl c))
  have inside (v) : M.bag v ⊆ H.vertexSet := by
    intro w hw
    by_contra h
    have hv := A.segregation.boundary_subset (some (.inl c)) v.property
    have hne : (⟨w, hw⟩ : M.bag v) ≠ ⟨v.val, hroot v⟩ := by
      intro he
      have hwv : w = v.val := congrArg Subtype.val he
      exact h (hwv.symm ▸ hv)
    obtain ⟨P⟩ := (M.connected v).preconnected ⟨w, hw⟩ ⟨v.val, hroot v⟩
    have hadj := Walk.adj_snd (p := P) (Walk.not_nil_of_ne hne)
    change H.skeleton.Adj w P.snd.val at hadj
    obtain ⟨_, _, hInc, _⟩ := hadj
    exact h (H.vertex_mem_of_inc hInc)
  exact ⟨hconn, restrictHostModel M inside, hroot⟩

theorem nonordinary_iff_exceptional (i : A.ActivePart) :
    i ∉ A.ordinaryParts ↔ i.val ∈ ExtDT2014.exceptionalPortrayalParts A.portrayal := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | none =>
    have hNo : cuffs A.portrayal.S = ∅ := by simpa using hi
    simp [ordinaryParts, ExtDT2014.exceptionalPortrayalParts, hNo]
  | some i =>
    cases i with
    | inl c => simp [ordinaryParts, ExtDT2014.exceptionalPortrayalParts]
    | inr Θ => simp [ordinaryParts, ExtDT2014.exceptionalPortrayalParts]

theorem ncard_nonordinary :
    (A.ordinaryParts)ᶜ.ncard = (ExtDT2014.exceptionalPortrayalParts A.portrayal).ncard := by
  have hImage : Subtype.val '' (A.ordinaryParts)ᶜ =
      ExtDT2014.exceptionalPortrayalParts A.portrayal := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact (A.nonordinary_iff_exceptional p).mp hp
    · intro p hp
      have hActive : (∃ j, p = some j) ∨ cuffs A.portrayal.S = ∅ := by
        rcases hp with ⟨Θ, rfl⟩ | ⟨_, h⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr h
      let i : A.ActivePart := ⟨p, hActive⟩
      exact ⟨i, (A.nonordinary_iff_exceptional i).mpr hp, rfl⟩
  rw [← hImage, ncard_image_of_injective _ Subtype.val_injective]

end Paper2.Integration.CappedArrangement
