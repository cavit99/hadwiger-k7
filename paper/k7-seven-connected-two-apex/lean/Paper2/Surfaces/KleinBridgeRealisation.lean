module

public import Paper2.Surfaces.DiscGluing
public import Paper2.Surfaces.LocallyPlanar
public import Paper2.Surfaces.KleinSurfaceTopology

/-! Graph ownership in the realisation of a locally planar extension. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor Surface

variable {W : Type} {H : SimpleGraph W}

theorem Subdivision.image_mono {V : Type} {G : SimpleGraph V} (M : Subdivision G H)
    {C D : G.Subgraph} (h : C ≤ D) : M.image C ≤ M.image D := by
  refine ⟨?_, ?_⟩
  · rintro x (⟨v,hv,rfl⟩ | ⟨u,v,huv,hx⟩)
    · exact Or.inl ⟨v,h.1 hv,rfl⟩
    · exact Or.inr ⟨u,v,h.2 huv,hx⟩
  · rintro x y ⟨u,v,huv,hxy⟩
    exact ⟨u,v,h.2 huv,hxy⟩

private abbrev offVertices (S : H.Subgraph)
    (C : (delete H S.verts).ConnectedComponent) : Set W :=
  Subtype.val '' C.supp

private theorem offVertices_avoids (S : H.Subgraph)
    (C : (delete H S.verts).ConnectedComponent) :
    Disjoint (offVertices S C) S.verts := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,_,rfl⟩ hx
  exact x.property hx

private def componentBridge (S : H.Subgraph)
    (C : (delete H S.verts).ConnectedComponent) : H.Subgraph where
  verts := offVertices S C ∪ {x ∈ S.verts | ∃ y ∈ offVertices S C, H.Adj x y}
  Adj x y := H.Adj x y ∧
    (x ∈ offVertices S C ∧ y ∈ offVertices S C ∪ S.verts ∨
      y ∈ offVertices S C ∧ x ∈ S.verts)
  adj_sub := And.left
  edge_vert := by
    rintro x y ⟨h,hx | hy⟩
    · exact Or.inl hx.1
    · exact Or.inr ⟨hy.2,y,hy.1,h⟩
  symm := ⟨by
    rintro x y ⟨h,⟨hx,hy | hy⟩ | ⟨hy,hx⟩⟩
    · exact ⟨h.symm,Or.inl ⟨hy,Or.inl hx⟩⟩
    · exact ⟨h.symm,Or.inr ⟨hx,hy⟩⟩
    · exact ⟨h.symm,Or.inl ⟨hy,Or.inr hx⟩⟩⟩

private theorem componentBridge_isBridge (S : H.Subgraph)
    (C : (delete H S.verts).ConnectedComponent) :
    IsBridge S (componentBridge S C) :=
  Or.inr ⟨C,rfl,fun _ _ => Iff.rfl⟩

private theorem IsBridge.eq_componentBridge_of_mem {S B : H.Subgraph} (hB : IsBridge S B)
    {x : W} (hx : x ∈ B.verts) (hOff : x ∉ S.verts) :
    B = componentBridge S ((delete H S.verts).connectedComponentMk ⟨x,hOff⟩) := by
  rcases hB with ⟨u,hu,v,hv,_,_,hVerts,_⟩ | ⟨C,hVerts,hAdj⟩
  · rw [hVerts] at hx
    exact (hOff (hx.elim (fun he => he.symm ▸ hu) (fun he => he.symm ▸ hv))).elim
  · have hJ : x ∈ offVertices S C := by
      rw [hVerts] at hx
      exact hx.resolve_right (fun he => hOff he.1)
    obtain ⟨z,hz,he⟩ := hJ
    have hez : z = ⟨x,hOff⟩ := Subtype.ext he
    subst z
    rw [(ConnectedComponent.mem_supp_iff _ _).mp hz]
    exact Subgraph.ext hVerts (funext₂ fun u v => propext (hAdj u v))

/-- Every vertex off the subdivision belongs to a unique subdivision
bridge, including any component with no attachment on the subdivision. -/
theorem existsUnique_bridge_of_off_vertex (S : H.Subgraph) {x : W} (hx : x ∉ S.verts) :
    ∃! B : {B : H.Subgraph // IsBridge S B}, x ∈ B.val.verts := by
  let C := (delete H S.verts).connectedComponentMk ⟨x,hx⟩
  refine ⟨⟨componentBridge S C,componentBridge_isBridge S C⟩,
    Or.inl ⟨⟨x,hx⟩,rfl,rfl⟩, fun B hB => ?_⟩
  exact Subtype.ext (B.property.eq_componentBridge_of_mem hB hx)

private theorem bridge_adj_not_skeleton {S B : H.Subgraph} (hB : IsBridge S B)
    {x y : W} (hxy : B.Adj x y) : ¬ S.Adj x y := by
  rcases hB with ⟨u,_,v,_,_,hn,_,hAdj⟩ | ⟨C,_,hAdj⟩
  · rcases (hAdj x y).mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn
    · exact fun h => hn h.symm
  · intro hS
    rcases ((hAdj x y).mp hxy).2 with h | h
    · exact Set.disjoint_left.mp (offVertices_avoids S C) h.1 hS.fst_mem
    · exact Set.disjoint_left.mp (offVertices_avoids S C) h.1 hS.snd_mem

private theorem exists_bridge_of_off_edge (S : H.Subgraph) {x y : W}
    (hxy : H.Adj x y) (hx : x ∉ S.verts) :
    ∃ B : {B : H.Subgraph // IsBridge S B}, B.val.Adj x y := by
  let C := (delete H S.verts).connectedComponentMk ⟨x,hx⟩
  refine ⟨⟨componentBridge S C,componentBridge_isBridge S C⟩, hxy, Or.inl ⟨⟨⟨x,hx⟩,rfl,rfl⟩,?_⟩⟩
  by_cases hy : y ∈ S.verts
  · exact Or.inr hy
  · have h : (delete H S.verts).Adj ⟨y,hy⟩ ⟨x,hx⟩ := hxy.symm
    exact Or.inl ⟨⟨y,hy⟩, ConnectedComponent.sound h.reachable, rfl⟩

/-- Every host edge absent from the subdivision lies in a bridge. -/
theorem exists_bridge_of_edge (S : H.Subgraph) {x y : W}
    (hxy : H.Adj x y) (hS : ¬ S.Adj x y) :
    ∃ B : {B : H.Subgraph // IsBridge S B}, B.val.Adj x y := by
  by_cases hx : x ∈ S.verts
  · by_cases hy : y ∈ S.verts
    · refine ⟨⟨H.subgraphOfAdj hxy, Or.inl ⟨x,hx,y,hy,hxy,hS,rfl,?_⟩⟩,rfl⟩
      intro u v
      change s(x,y) = s(u,v) ↔ _
      rw [eq_comm, Sym2.eq_iff]
    · obtain ⟨B,hB⟩ := exists_bridge_of_off_edge S hxy.symm hy
      exact ⟨B,hB.symm⟩
  · exact exists_bridge_of_off_edge S hxy hx

variable {S : H.Subgraph} {D : Disks H}

/-- The subgraph in a face, with its boundary edges included. The selected
bridge edges are the additional edges. -/
def bridgePatch (assign : {B : H.Subgraph // IsBridge S B} → H.Subgraph)
    (C : H.Subgraph) : H.Subgraph :=
  C ⊔ ⨆ B, ⨆ (_ : assign B = C), B.val

private theorem bridgePatch_vertex_iff (assign : {B : H.Subgraph // IsBridge S B} → H.Subgraph)
    {x : W} {C : H.Subgraph} (hC : C ≤ S) (hx : x ∉ S.verts) :
    x ∈ (bridgePatch assign C).verts ↔ ∃ B, assign B = C ∧ x ∈ B.val.verts := by
  simp only [bridgePatch, Subgraph.verts_sup, Subgraph.verts_iSup, mem_union, mem_iUnion, exists_prop]
  exact or_iff_right (fun hxC => hx (hC.1 hxC))

private theorem bridgePatch_adj_iff (assign : {B : H.Subgraph // IsBridge S B} → H.Subgraph)
    {x y : W} {C : H.Subgraph} (hC : C ≤ S) (hS : ¬ S.Adj x y) :
    (bridgePatch assign C).Adj x y ↔ ∃ B, assign B = C ∧ B.val.Adj x y := by
  simp only [bridgePatch, Subgraph.sup_adj, Subgraph.iSup_adj, exists_prop]
  exact or_iff_right (fun he => hS (hC.2 he))

private theorem bridgePatch_adj_on_skeleton
    (assign : {B : H.Subgraph // IsBridge S B} → H.Subgraph) {x y : W} {C : H.Subgraph}
    (h : (bridgePatch assign C).Adj x y) (hS : S.Adj x y) : C.Adj x y := by
  simp only [bridgePatch, Subgraph.sup_adj, Subgraph.iSup_adj] at h
  exact h.resolve_right (fun ⟨B,_,he⟩ => bridge_adj_not_skeleton B.property he hS)

/-- An off-subdivision vertex occurs in exactly one face patch. -/
theorem existsUnique_bridgePatch_of_off_vertex
    (assign : {B : H.Subgraph // IsBridge S B} → H.Subgraph)
    (hAssign : ∀ B, assign B ∈ D) (hBoundary : ∀ C ∈ D, C ≤ S)
    {x : W} (hx : x ∉ S.verts) :
    ∃! C : D, x ∈ (bridgePatch assign C.val).verts := by
  obtain ⟨B,hB,hUnique⟩ := existsUnique_bridge_of_off_vertex S hx
  refine ⟨⟨assign B,hAssign B⟩,(bridgePatch_vertex_iff assign
    (hBoundary _ (hAssign B)) hx).mpr ⟨B,rfl,hB⟩,?_⟩
  intro C hC
  obtain ⟨B',he,hB'⟩ := (bridgePatch_vertex_iff assign (hBoundary _ C.property) hx).mp hC
  exact Subtype.ext ((hUnique B' hB') ▸ he.symm)

private theorem bridgePatch_inter_skeleton
    (assign : {B : H.Subgraph // IsBridge S B} → H.Subgraph)
    (hAttach : ∀ B, B.val.verts ∩ S.verts ⊆ (assign B).verts) (C : H.Subgraph) :
    bridgePatch assign C ⊓ S ≤ C := by
  refine ⟨?_, fun _ _ h => bridgePatch_adj_on_skeleton assign h.1 h.2⟩
  intro x hx
  obtain ⟨hP,hS⟩ := (show x ∈ (bridgePatch assign C).verts ∩ S.verts from hx)
  simp only [bridgePatch, Subgraph.verts_sup, Subgraph.verts_iSup, mem_union, mem_iUnion] at hP
  rcases hP with hC | ⟨B,he,hB⟩
  · exact hC
  · exact he ▸ (hAttach B ⟨hB,hS⟩)

/-- A labelled drawing of the literal vertices and edges of a subgraph. -/
abbrev SubgraphDrawing (s : SurfaceKind) (K : H.Subgraph) :=
  LabelledDrawing s (fun (x : K.verts) (e : K.edgeSet) => x.val ∈ e.val)

/-- A patch lies inside its face off the subdivision and uses the
prescribed points at every common vertex. Boundary edges of the patch
are subsequently owned by the subdivision drawing. -/
structure BridgePatchDrawing {s : SurfaceKind} (K : H.Subgraph)
    (base : SubgraphDrawing s S) (region : Set s.Space) where
  drawing : SubgraphDrawing s K
  on_base : ∀ (v : K.verts) (hv : v.val ∈ S.verts),
    (drawing.vertex v).val = (base.vertex ⟨v.val,hv⟩).val
  inside_vertex : ∀ (v : K.verts), v.val ∉ S.verts → (drawing.vertex v).val ∈ region
  inside_edge : ∀ (e : K.edgeSet), e.val ∉ S.edgeSet → (drawing.edge e).val ⊆ region

/-- Transport a plane patch through a chart defined on its drawn set.
The point and line conditions separate the interior from the rim. -/
theorem BridgePatchDrawing.of_plane_chart {s : SurfaceKind} [T2Space s.Space] [Finite W]
    {K : H.Subgraph} {base : SubgraphDrawing s S} {region : Set s.Space}
    (P : HP25.PlaneEmbedding K.spanningCoe K.verts) (f : ℂ → s.Space)
    (hf : ContinuousOn f P.U) (hi : InjOn f P.U)
    (hRim : ∀ (x : K.verts) (hx : x.val ∈ S.verts),
      f (P.pt x.val) = (base.vertex ⟨x.val,hx⟩).val)
    (hVert : ∀ (x : K.verts), x.val ∉ S.verts → f (P.pt x.val) ∈ region)
    (hEdge : ∀ {x y}, K.Adj x y → ¬ S.Adj x y →
      f '' (P.line x y \ {P.pt x,P.pt y}) ⊆ region) :
    Nonempty (BridgePatchDrawing K base region) := by
  have hPt (v : K.verts) : P.pt v.val ∈ P.U := Or.inl (mem_image_of_mem _ v.property)
  have lineIn {a b : W} (h : K.Adj a b) : P.line a b ⊆ P.U := by
    intro z hz
    exact Or.inr (mem_iUnion₂.mpr ⟨a,h.fst_mem,mem_iUnion₂.mpr
      ⟨b,h.snd_mem,mem_iUnion.mpr ⟨h,hz⟩⟩⟩)
  have arcData (e : K.edgeSet) :
      ∃ (u v : K.verts) (γ : unitInterval ≃ₜ P.line u.val v.val),
        e.val = s(u.val,v.val) ∧ K.Adj u.val v.val ∧
          (γ 0).val = P.pt u.val ∧ (γ 1).val = P.pt v.val := by
    obtain ⟨⟨u,v⟩,h⟩ := e
    obtain ⟨γ,h₀,h₁⟩ := P.isLine u h.fst_mem v h.snd_mem h
    exact ⟨⟨u,h.fst_mem⟩,⟨v,h.snd_mem⟩,γ,rfl,h,h₀,h₁⟩
  choose l r γ hLabel hAdj h₀ h₁ using arcData
  have no_mid_vertex (e : K.edgeSet) (t : unitInterval) (ht : t ∈ arcInterior)
      (v : K.verts) (hv : (γ e t).val = P.pt v.val) : False := by
    have he := P.avoid _ (l e).property _ (r e).property (hAdj e) _ v.property
      (hv ▸ (γ e t).property)
    rcases he with he | he
    · have hzero : t = 0 := (γ e).injective (Subtype.ext (by rw [hv,he,h₀ e]))
      subst t
      exact (lt_irrefl (0 : ℝ)) ht.1
    · have hone : t = 1 := (γ e).injective (Subtype.ext (by rw [hv,he,h₁ e]))
      subst t
      exact (lt_irrefl (1 : ℝ)) ht.2
  let A : ArcLayout s (fun (v : K.verts) (e : K.edgeSet) => v.val ∈ e.val) := {
    point := ⟨fun v => f (P.pt v.val),
      fun v w h => Subtype.ext (P.injOn v.property w.property (hi (hPt v) (hPt w) h))⟩
    first := l
    last := r
    incident := fun v e => by
      rw [hLabel e, Sym2.mem_iff]
      exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
    arc := fun e t => f (γ e t).val
    continuous := fun e =>
      hf.comp_continuous (continuous_subtype_val.comp (γ e).continuous)
        (fun t => lineIn (hAdj e) (γ e t).property)
    injective := fun e _ _ h => (γ e).injective (Subtype.ext
      (hi (lineIn (hAdj e) (γ e _).property) (lineIn (hAdj e) (γ e _).property) h))
    at_first := fun e => congrArg f (h₀ e)
    at_last := fun e => congrArg f (h₁ e)
    avoids_vertices := by
      intro e
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,he⟩ ⟨v,rfl⟩
      exact no_mid_vertex e t ht v (hi (lineIn (hAdj e) (γ e t).property) (hPt v) he)
    disjoint := by
      intro e e' hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,he⟩ ⟨u,_,rfl⟩
      have hneq : s((l e).val,(r e).val) ≠ s((l e').val,(r e').val) :=
        fun heq => hne (Subtype.ext ((hLabel e).trans (heq.trans (hLabel e').symm)))
      have hmeet := hi (lineIn (hAdj e) (γ e t).property)
        (lineIn (hAdj e') (γ e' u).property) he
      obtain ⟨v,hv,hpv⟩ := P.inter _ (l e).property _ (r e).property
        _ (l e').property _ (r e').property (hAdj e) (hAdj e') hneq
        ⟨(γ e t).property,hmeet.symm ▸ (γ e' u).property⟩
      have hvK : v ∈ K.verts := hv.1.elim (fun h => h.symm ▸ (l e).property)
        (fun h => h.symm ▸ (r e).property)
      exact no_mid_vertex e t ht ⟨v,hvK⟩ hpv.symm }
  refine ⟨⟨A.toLabelledDrawing,hRim,hVert,?_⟩⟩
  intro e he
  change A.openEdge e ⊆ region
  rintro _ ⟨t,ht,rfl⟩
  have hNS : ¬ S.Adj (l e).val (r e).val := fun h => he ((hLabel e).symm ▸
    (show s((l e).val,(r e).val) ∈ S.edgeSet from h))
  apply hEdge (hAdj e) hNS
  refine ⟨(γ e t).val,⟨(γ e t).property,?_⟩,rfl⟩
  rintro (h | h)
  · exact no_mid_vertex e t ht (l e) h
  · exact no_mid_vertex e t ht (r e) h

private theorem select_labelled_edges {s : SurfaceKind} [T2Space s.Space]
    {V E F : Type} [Finite V] [Finite F] {inc : V → E → Prop}
    (L : LabelledDrawing s inc) (f : F ↪ E)
    (hLoopless : ∀ e, ∃ u v, u ≠ v ∧ inc u e ∧ inc v e) :
    ∃ L' : LabelledDrawing s (fun v e => inc v (f e)),
      (∀ v, (L'.vertex v).val = (L.vertex v).val) ∧
      ∀ e, (L'.edge e).val = (L.edge (f e)).val := by
  obtain ⟨A,hPt,hEdge⟩ := L.exists_arcLayout hLoopless
  let B : ArcLayout s (fun v e => inc v (f e)) := {
    point := A.point
    first := A.first ∘ f
    last := A.last ∘ f
    incident := fun v e => A.incident v (f e)
    arc := A.arc ∘ f
    continuous := fun e => A.continuous (f e)
    injective := fun e => A.injective (f e)
    at_first := fun e => A.at_first (f e)
    at_last := fun e => A.at_last (f e)
    avoids_vertices := fun e => A.avoids_vertices (f e)
    disjoint := by
      intro e g hne
      exact A.disjoint (fun he => hne (f.injective he)) }
  exact ⟨B.toLabelledDrawing,hPt,fun e => hEdge (f e)⟩

/-- Glue the host's bridges into the faces of a drawn subdivision. The
face realisation hypothesis concerns one closed patch at a time, with
its prescribed boundary and the supplied unbounded-face embedding. -/
theorem exists_drawing_of_locallyPlanar {s : SurfaceKind} [T2Space s.Space] [Finite W]
    (localPlanarity : LocallyPlanar S D) (hBoundary : ∀ C ∈ D, C ≤ S)
    (base : SubgraphDrawing s S) (faces : D → Set s.Space)
    (hFaces : Pairwise fun C C' => Disjoint (faces C) (faces C'))
    (hOffDrawing : ∀ C, Disjoint base.drawing.U (faces C))
    (realise : ∀ (C : D) (K : H.Subgraph), C.val ≤ K → K ⊓ S ≤ C.val →
      BoundsUnboundedFace C.val K → Nonempty (BridgePatchDrawing K base (faces C))) :
    Nonempty (SimpleDrawing s H) := by
  classical
  obtain ⟨assign,hAssign,hPlane⟩ := localPlanarity
  have hPatch (C : D) : Nonempty (BridgePatchDrawing (bridgePatch assign C.val) base (faces C)) :=
    realise C _ le_sup_left (bridgePatch_inter_skeleton assign (fun B => (hAssign B).2) C.val)
      (hPlane _ C.property)
  let patch (C : D) := Classical.choice (hPatch C)
  let piece : Option D → H.Subgraph
    | none => S
    | some C => bridgePatch assign C.val
  let drawing (i : Option D) : SubgraphDrawing s (piece i) :=
    match i with
    | none => base
    | some C => (patch C).drawing
  let region : Option D → Set s.Space
    | none => base.drawing.U
    | some C => faces C
  have hRegion : Pairwise fun i j => Disjoint (region i) (region j) := by
    rintro (_ | C) (_ | C') h
    · exact (h rfl).elim
    · exact hOffDrawing C'
    · exact (hOffDrawing C).symm
    · exact hFaces (fun he => h (congrArg some he))
  let faceFor (x : W) (hx : x ∉ S.verts) : D :=
    Classical.choose (existsUnique_bridgePatch_of_off_vertex assign
      (fun B => (hAssign B).1) hBoundary hx)
  have hFaceFor (x : W) (hx : x ∉ S.verts) :
      x ∈ (bridgePatch assign (faceFor x hx).val).verts ∧
        ∀ C : D, x ∈ (bridgePatch assign C.val).verts → C = faceFor x hx :=
    Classical.choose_spec (existsUnique_bridgePatch_of_off_vertex assign
      (fun B => (hAssign B).1) hBoundary hx)
  let vOwner (x : W) : Option D := if hx : x ∈ S.verts then none else some (faceFor x hx)
  have hvOwner (x : W) : x ∈ (piece (vOwner x)).verts := by
    by_cases hx : x ∈ S.verts
    · simp [vOwner,piece,hx]
    · simpa [vOwner,piece,hx] using (hFaceFor x hx).1
  let pt (x : W) : s.Space := if hx : x ∈ S.verts then (base.vertex ⟨x,hx⟩).val
    else ((patch (faceFor x hx)).drawing.vertex ⟨x,(hFaceFor x hx).1⟩).val
  have hCorePt (x : S.verts) : pt x.val = (base.vertex x).val := by
    obtain ⟨v,hv⟩ := x
    simp [pt,hv]
  have hSomePt (C : D) (x : (bridgePatch assign C.val).verts) :
      pt x.val = ((patch C).drawing.vertex x).val := by
    obtain ⟨x,hxC⟩ := x
    by_cases hx : x ∈ S.verts
    · exact (hCorePt ⟨x,hx⟩).trans ((patch C).on_base ⟨x,hxC⟩ hx).symm
    · have h := (hFaceFor x hx).2 C hxC
      subst C
      simp [pt,hx]
  have hPt (i : Option D) (x : (piece i).verts) :
      pt x.val = ((drawing i).vertex x).val := by
    cases i with
    | none => exact hCorePt x
    | some C => exact hSomePt C x
  have hPtRegion (x : W) : pt x ∈ region (vOwner x) := by
    by_cases hx : x ∈ S.verts
    · simpa [vOwner,hx,region,hCorePt ⟨x,hx⟩] using
        base.drawing.V_subset_U (base.vertex ⟨x,hx⟩).property
    · have hX := (hFaceFor x hx).1
      rw [hSomePt (faceFor x hx) ⟨x,hX⟩]
      simpa [vOwner,hx,region] using (patch (faceFor x hx)).inside_vertex ⟨x,hX⟩ hx
  have ptInj : Function.Injective pt := by
    intro x y he
    by_cases h : vOwner x = vOwner y
    · let x' : (piece (vOwner y)).verts := ⟨x,h ▸ hvOwner x⟩
      let y' : (piece (vOwner y)).verts := ⟨y,hvOwner y⟩
      have hEq : ((drawing (vOwner y)).vertex x').val = ((drawing (vOwner y)).vertex y').val :=
        (hPt _ x').symm.trans (he.trans (hPt _ y'))
      exact congrArg Subtype.val ((drawing (vOwner y)).vertex.injective (Subtype.ext hEq))
    · exact (Set.disjoint_left.mp (hRegion h) (hPtRegion x) (he.symm ▸ hPtRegion y)).elim
  have existsOwner (e : H.edgeSet) :
      ∃ i : Option D, e.val ∈ (piece i).edgeSet ∧ (i = none ↔ e.val ∈ S.edgeSet) := by
    by_cases he : e.val ∈ S.edgeSet
    · exact ⟨none,he,⟨fun _ => he,fun _ => rfl⟩⟩
    · obtain ⟨⟨x,y⟩,hxy⟩ := e
      obtain ⟨B,hB⟩ := exists_bridge_of_edge S hxy he
      let C : D := ⟨assign B,(hAssign B).1⟩
      have hK := (bridgePatch_adj_iff assign (hBoundary _ C.property) he).mpr ⟨B,rfl,hB⟩
      exact ⟨some C,hK,Iff.intro (fun hn => (Option.some_ne_none _ hn).elim) (fun h => (he h).elim)⟩
  let owner (e : H.edgeSet) := Classical.choose (existsOwner e)
  have hOwner (e : H.edgeSet) :
      e.val ∈ (piece (owner e)).edgeSet ∧ (owner e = none ↔ e.val ∈ S.edgeSet) :=
    Classical.choose_spec (existsOwner e)
  let select (i : Option D) : {e : H.edgeSet // owner e = i} ↪ (piece i).edgeSet :=
    ⟨fun e => ⟨e.val.val,Eq.mp (congrArg (fun j => e.val.val ∈ (piece j).edgeSet) e.property)
      (hOwner e.val).1⟩,
      fun _ _ h => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun x : (piece i).edgeSet => x.val) h⟩
  have localLoopless (i : Option D) (e : (piece i).edgeSet) :
      ∃ u v : (piece i).verts, u ≠ v ∧ u.val ∈ e.val ∧ v.val ∈ e.val := by
    obtain ⟨⟨x,y⟩,hxy⟩ := e
    exact ⟨⟨x,hxy.fst_mem⟩,⟨y,hxy.snd_mem⟩,fun h => (H.ne_of_adj hxy.adj_sub)
      (congrArg Subtype.val h),Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
  choose selected hSelectedPt hSelectedEdge using fun i =>
    select_labelled_edges (drawing i) (select i) (localLoopless i)
  have hEdgeInside (i : Option D) (e : {e : H.edgeSet // owner e = i}) :
      ((selected i).edge e).val ⊆ region i := by
    rw [hSelectedEdge]
    cases i with
    | none =>
      exact fun _ hz => (((base.edge (select none e)).property.2.1 hz).1)
    | some C =>
      exact (patch C).inside_edge (select (some C) e)
        (fun he => Option.some_ne_none _ (e.property.symm.trans ((hOwner e.val).2.mpr he)))
  have hFromRegion (i : Option D) (x : W) (hx : pt x ∈ region i) : x ∈ (piece i).verts := by
    have hi : vOwner x = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hRegion hn) (hPtRegion x) hx
    exact hi ▸ hvOwner x
  have hostLoopless (e : H.edgeSet) : ∃ x y : W, x ≠ y ∧ x ∈ e.val ∧ y ∈ e.val := by
    obtain ⟨⟨x,y⟩,hxy⟩ := e
    exact ⟨x,y,hxy.ne,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
  obtain ⟨F,_,_⟩ := glue_owned_drawings ⟨pt,ptInj⟩ owner (fun i => (piece i).verts) region hRegion
    selected (fun i x => (hSelectedPt i x).trans (hPt i x).symm)
    (fun v e hv => Subgraph.mem_verts_of_mem_edge (hOwner e).1 hv)
    hostLoopless hEdgeInside hFromRegion
  exact ⟨F⟩

end Paper2.Surfaces.HegdeThomas
