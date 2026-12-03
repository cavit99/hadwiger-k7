module

public import Paper2.Surfaces.ArrangementTorso
public import Paper2.Surfaces.ArrangementExterior
public import Paper2.Surfaces.LowContactProfiles
import Mathlib.Data.Set.Card.Arithmetic

/-! Return the retained graph from the linked-cell torso to the original
host labels. Excursions through omitted ordinary interiors become steps
in the boundary clique, so they cannot create a fourth retained contact. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation

open SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  (S : ApexSegregation G A I) (ordinary : Set I)

private theorem torso_adj_of_boundary {i : I} (hi : i ∈ ordinary)
    {x y : S.torsoVertices ordinary} (hx : x.val ∈ S.boundary i)
    (hy : y.val ∈ S.boundary i) (hne : x ≠ y) : (S.torso ordinary).Adj x y :=
  ⟨hne,Or.inl (Or.inl ⟨i,hi,hx,hy⟩)⟩

/-- The torso contains every literal edge on the retained host labels. -/
theorem torso_adj_of_adj {x y : S.torsoVertices ordinary} (hxy : G.Adj x.val y.val) :
    (S.torso ordinary).Adj x y := by
  have hA (z : S.torsoVertices ordinary) : z.val ∉ A :=
    Set.disjoint_left.mp (S.torsoVertices_disjoint ordinary) z.property
  have hne : x ≠ y := fun h => hxy.ne (congrArg Subtype.val h)
  obtain ⟨i,he⟩ := S.cover (hA x) (hA y) hxy
  by_cases hi : i ∈ ordinary
  · exact S.torso_adj_of_boundary ordinary hi
      (S.ordinary_torso_vertex_mem_boundary ordinary hi ((S.society i).edge_vert he) x.property)
      (S.ordinary_torso_vertex_mem_boundary ordinary hi
        ((S.society i).edge_vert ((S.society i).symm.symm _ _ he)) y.property) hne
  · exact ⟨hne,Or.inl (Or.inr ⟨i,hi,he⟩)⟩

/-- Restore the subtype of a retained torso label. -/
noncomputable def hostInducedToTorso (W : Set (S.torsoVertices ordinary)) :
    G.induce (Subtype.val '' W) →g (S.torso ordinary).induce W where
  toFun x := ⟨x.property.choose,x.property.choose_spec.1⟩
  map_rel' := by
    intro x y h
    apply S.torso_adj_of_adj ordinary
    change G.Adj x.property.choose.val y.property.choose.val
    rw [x.property.choose_spec.2,y.property.choose_spec.2]
    exact h

theorem hostInducedToTorso_label (W : Set (S.torsoVertices ordinary))
    (x : (Subtype.val '' W : Set V)) : (S.hostInducedToTorso ordinary W x).val.val = x.val :=
  x.property.choose_spec.2

theorem hostInducedToTorso_injective (W : Set (S.torsoVertices ordinary)) :
    Function.Injective (S.hostInducedToTorso ordinary W) := by
  intro x y h
  apply Subtype.ext
  exact (S.hostInducedToTorso_label ordinary W x).symm.trans
    ((congrArg (fun z : W => z.val.val) h).trans (S.hostInducedToTorso_label ordinary W y))

/-- A host component meeting the torso maps its contacts into those of
one omitted torso component. A host component disjoint from the torso
stays in a single ordinary society and meets the retained vertices only
on its boundary. -/
theorem host_omitted_component_contact_bound_of_torso [Finite V]
    (hCover : ∀ x ∉ A, ∃ i, x ∈ (S.society i).verts)
    (hSmall : ∀ i ∈ ordinary, (S.boundary i).ncard ≤ 3)
    (K W : Set (S.torsoVertices ordinary))
    (hTorso : ∀ C : (delete (S.torso ordinary) (K ∪ W)).ConnectedComponent,
      (componentContacts C W).ncard ≤ 3)
    (C : (delete G ((A ∪ Subtype.val '' K) ∪ Subtype.val '' W)).ConnectedComponent) :
    (componentContacts C (Subtype.val '' W)).ncard ≤ 3 := by
  classical
  let X := S.torsoVertices ordinary
  let Z : Set V := (A ∪ Subtype.val '' K) ∪ Subtype.val '' W
  let H := delete G Z
  let J := delete (S.torso ordinary) (K ∪ W)
  have hOff (x : ↥(Zᶜ)) : x.val ∉ A := fun h => x.property (Or.inl (Or.inl h))
  have hImage {x : X} (hx : x ∈ K ∪ W) : x.val ∈ Z := by
    rcases hx with h | h
    · exact Or.inl (Or.inr (mem_image_of_mem _ h))
    · exact Or.inr (mem_image_of_mem _ h)
  let lift (x : ↥(Zᶜ)) (hx : x.val ∈ X) : ↥((K ∪ W : Set X)ᶜ) :=
    ⟨⟨x.val,hx⟩,fun h => x.property (hImage h)⟩
  have hOwner {i j : I} {x : V} (hx : x ∉ X)
      (hi : x ∈ (S.society i).verts) (hj : x ∈ (S.society j).verts) : i = j := by
    by_contra hne
    exact hx (S.boundary_subset_torsoVertices ordinary i (S.shared hne ⟨hi,hj⟩))
  have hOrdinary {i : I} {x : V} (hx : x ∉ X) (hi : x ∈ (S.society i).verts) :
      i ∈ ordinary := by
    by_contra hn
    exact hx (S.society_subset_torsoVertices ordinary hn hi)
  by_cases hRoot : ∃ x ∈ C.supp, x.val ∈ X
  · obtain ⟨x,hx,hX⟩ := hRoot
    let D := J.connectedComponentMk (lift x hX)
    let mark (y : ↥(Zᶜ)) : Prop := ∃ u ∈ D.supp,
      u.val.val = y.val ∨ ∃ i ∈ ordinary,
        y.val ∈ (S.society i).verts ∧ y.val ∉ X ∧ u.val.val ∈ S.boundary i
    have hAnchor (u : ↥((K ∪ W : Set X)ᶜ)) (hu : u ∈ D.supp) {i : I} (hi : i ∈ ordinary)
        (huB : u.val.val ∈ S.boundary i) (y : ↥(Zᶜ)) (hyX : y.val ∈ X)
        (hyB : y.val ∈ S.boundary i) : lift y hyX ∈ D.supp := by
      by_cases h : u = lift y hyX
      · exact h ▸ hu
      · have hne : u.val ≠ (lift y hyX).val := fun he => h (Subtype.ext he)
        exact D.mem_supp_of_adj_mem_supp hu (S.torso_adj_of_boundary ordinary hi huB hyB hne)
    have hStep {y z : ↥(Zᶜ)} (hy : mark y) (hyz : H.Adj y z) : mark z := by
      have he : G.Adj y.val z.val := hyz
      obtain ⟨u,hu,huY | hInterior⟩ := hy
      · have hyX : y.val ∈ X := huY ▸ u.val.property
        by_cases hzX : z.val ∈ X
        · have hAdj : J.Adj u (lift z hzX) :=
            S.torso_adj_of_adj ordinary (huY.symm ▸ he)
          exact ⟨lift z hzX,D.mem_supp_of_adj_mem_supp hu hAdj,Or.inl rfl⟩
        · obtain ⟨i,hi⟩ := S.cover (hOff y) (hOff z) he
          have hzi := (S.society i).edge_vert ((S.society i).symm.symm _ _ hi)
          have hio := hOrdinary hzX hzi
          have hBy := S.ordinary_torso_vertex_mem_boundary ordinary hio
            ((S.society i).edge_vert hi) hyX
          exact ⟨u,hu,Or.inr ⟨i,hio,hzi,hzX,huY.symm ▸ hBy⟩⟩
      · obtain ⟨i,hi,hyI,hyX,huB⟩ := hInterior
        obtain ⟨j,hj⟩ := S.cover (hOff y) (hOff z) he
        have hij := hOwner hyX hyI ((S.society j).edge_vert hj)
        subst j
        have hzI := (S.society i).edge_vert ((S.society i).symm.symm _ _ hj)
        by_cases hzX : z.val ∈ X
        · have hzB := S.ordinary_torso_vertex_mem_boundary ordinary hi hzI hzX
          exact ⟨lift z hzX,hAnchor u hu hi huB z hzX hzB,Or.inl rfl⟩
        · exact ⟨u,hu,Or.inr ⟨i,hi,hzI,hzX,huB⟩⟩
    have hStay {u v : ↥(Zᶜ)} (p : H.Walk u v) (hu : mark u) : mark v := by
      induction p with
      | nil => exact hu
      | cons h _ ih => exact ih (hStep hu h)
    have hMarks (y : ↥(Zᶜ)) (hy : y ∈ C.supp) : mark y := by
      obtain ⟨p⟩ := C.reachable_of_mem_supp hx hy
      exact hStay p ⟨lift x hX,rfl,Or.inl rfl⟩
    have hSub : componentContacts C (Subtype.val '' W) ⊆ Subtype.val '' componentContacts D W := by
      rintro _ ⟨⟨w,hw,rfl⟩,y,hy,hyw⟩
      refine ⟨w,⟨hw,?_⟩,rfl⟩
      obtain ⟨u,hu,huY | hInterior⟩ := hMarks y hy
      · exact ⟨u,hu,S.torso_adj_of_adj ordinary (huY.symm ▸ hyw)⟩
      · obtain ⟨i,hi,hyI,hyX,huB⟩ := hInterior
        have hwA := Set.disjoint_left.mp (S.torsoVertices_disjoint ordinary) w.property
        obtain ⟨j,hj⟩ := S.cover (hOff y) hwA hyw
        have hij := hOwner hyX hyI ((S.society j).edge_vert hj)
        subst j
        have hwI := (S.society i).edge_vert ((S.society i).symm.symm _ _ hj)
        have hwB := S.ordinary_torso_vertex_mem_boundary ordinary hi hwI w.property
        exact ⟨u,hu,S.torso_adj_of_boundary ordinary hi huB hwB
          (fun h => u.property (Or.inr (h.symm ▸ hw)))⟩
    exact (ncard_le_ncard hSub).trans (by
      rw [ncard_image_of_injective _ Subtype.val_injective]
      exact hTorso D)
  · have hNo (x : ↥(Zᶜ)) (hx : x ∈ C.supp) : x.val ∉ X := fun h => hRoot ⟨x,hx,h⟩
    obtain ⟨x,hx⟩ := C.nonempty_supp
    obtain ⟨i,hi⟩ := hCover x.val (hOff x)
    have hio := hOrdinary (hNo x hx) hi
    have hStay {u v : ↥(Zᶜ)} (p : H.Walk u v) (hu : u ∈ C.supp)
        (huI : u.val ∈ (S.society i).verts) : v.val ∈ (S.society i).verts := by
      induction p with
      | nil => exact huI
      | @cons a b c h _ ih =>
        have hb := C.mem_supp_of_adj_mem_supp hu h
        obtain ⟨j,hj⟩ := S.cover (hOff a) (hOff b) (show G.Adj a.val b.val from h)
        have hij := hOwner (hNo a hu) huI ((S.society j).edge_vert hj)
        subst j
        exact ih hb ((S.society i).edge_vert ((S.society i).symm.symm _ _ hj))
    have hSub : componentContacts C (Subtype.val '' W) ⊆ S.boundary i := by
      rintro _ ⟨⟨w,_,rfl⟩,y,hy,hyw⟩
      obtain ⟨p⟩ := C.reachable_of_mem_supp hx hy
      have hyI := hStay p hx hi
      have hwA := Set.disjoint_left.mp (S.torsoVertices_disjoint ordinary) w.property
      obtain ⟨j,hj⟩ := S.cover (hOff y) hwA hyw
      have hij := hOwner (hNo y hy) hyI ((S.society j).edge_vert hj)
      subst j
      exact S.ordinary_torso_vertex_mem_boundary ordinary hio
        ((S.society i).edge_vert ((S.society i).symm.symm _ _ hj)) w.property
    exact (ncard_le_ncard hSub).trans (hSmall i hio)

/-- A bound on the contacts of the omitted torso components gives the
manuscript's contact bound in the original seven-connected host. -/
theorem host_contacts_bound_of_torso [Finite V]
    (hCover : ∀ x ∉ A, ∃ i, x ∈ (S.society i).verts)
    (hSmall : ∀ i ∈ ordinary, (S.boundary i).ncard ≤ 3)
    (K W : Set (S.torsoVertices ordinary))
    (hTorso : ∀ C : (delete (S.torso ordinary) (K ∪ W)).ConnectedComponent,
      (componentContacts C W).ncard ≤ 3)
    (hConn : IsSevenConnected G) (hFree : ¬ HasK7Minor G) (hW : 4 ≤ W.ncard) :
    let A' := A ∪ Subtype.val '' K
    let W' := Subtype.val '' W
    ({x ∈ W' | ∃ y ∉ A' ∪ W', G.Adj x y} : Set V).ncard ≤ 291 * 2 ^ A'.ncard := by
  classical
  let A' := A ∪ Subtype.val '' K
  let W' := Subtype.val '' W
  let J := (delete G (A' ∪ W')).ConnectedComponent
  let : Fintype J := Fintype.ofFinite J
  have hW' : 4 ≤ W'.ncard := by
    change 4 ≤ (Subtype.val '' W).ncard
    rw [ncard_image_of_injective _ Subtype.val_injective]
    exact hW
  have hContacts (C : J) : (componentContacts C W').ncard ≤ 3 :=
    S.host_omitted_component_contact_bound_of_torso ordinary hCover hSmall K W hTorso C
  have hCount := low_contact_component_bound hConn hFree hW' hContacts
  have hCoverContacts : ({x ∈ W' | ∃ y ∉ A' ∪ W', G.Adj x y} : Set V) ⊆
      ⋃ C : J, componentContacts C W' := by
    rintro x ⟨hx,y,hy,hxy⟩
    let y' : ↥((A' ∪ W')ᶜ) := ⟨y,hy⟩
    exact mem_iUnion.mpr ⟨(delete G _).connectedComponentMk y',hx,y',rfl,hxy.symm⟩
  calc
    _ ≤ (⋃ C : J, componentContacts C W').ncard := ncard_le_ncard hCoverContacts
    _ ≤ ∑ C : J, (componentContacts C W').ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _C : J, 3 := Finset.sum_le_sum fun C _ => hContacts C
    _ = 3 * Nat.card J := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]
    _ ≤ 3 * (97 * 2 ^ A'.ncard) := Nat.mul_le_mul_left _ hCount
    _ = 291 * 2 ^ A'.ncard := by simp only [← Nat.mul_assoc,Nat.reduceMul]

end Paper2.Surfaces.ApexSegregation

namespace Paper2.Surfaces.ApexSegregation.Placed

open GraphMinor SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  (P : S.Placed ordinary s)

/-- A torso edge can use a drawn ordinary arc or the actual edge of a
distinguished society. -/
abbrev TorsoEdgeRepresentative : Type :=
  P.Edge ⊕ (Σ i : {i : I // i ∉ ordinary}, (S.society i.val).edgeSet)

/-- Both kinds of representatives use the original unordered endpoint labels. -/
def torsoRepresentativeEnds : P.TorsoEdgeRepresentative → Sym2 V
  | .inl e => s((P.graph.left e).val,(P.graph.right e).val)
  | .inr e => e.2.val

/-- Every ordinary arc supplies the edge of the torso with its endpoint labels. -/
def torsoOrdinaryEdge (e : P.Edge) : (S.torso ordinary).edgeSet :=
  let x : S.torsoVertices ordinary := ⟨(P.graph.left e).val,
    S.boundary_subset_torsoVertices ordinary (P.owner e) (P.ends e).1⟩
  let y : S.torsoVertices ordinary := ⟨(P.graph.right e).val,
    S.boundary_subset_torsoVertices ordinary (P.owner e) (P.ends e).2⟩
  ⟨s(x,y),
    fun h => P.graph.loopless e (Subtype.ext
      (congrArg (fun z : S.torsoVertices ordinary => z.val) h)),
    Or.inl (Or.inl ⟨P.owner e,P.ordinary_owner e,(P.ends e).1,(P.ends e).2⟩)⟩

/-- Choose one representative for every torso edge, giving priority to
the actual edges in distinguished societies. -/
theorem exists_torso_edge_representatives :
    ∃ rep : (S.torso ordinary).edgeSet → P.TorsoEdgeRepresentative,
      (∀ e, P.torsoRepresentativeEnds (rep e) = Sym2.map Subtype.val e.val) ∧
      (∀ e i (hi : i ∉ ordinary) (he : Sym2.map Subtype.val e.val ∈ (S.society i).edgeSet),
        rep e = .inr ⟨⟨i,hi⟩,⟨_,he⟩⟩) := by
  classical
  have hChoice (e : (S.torso ordinary).edgeSet) :
      ∃ r : P.TorsoEdgeRepresentative,
        P.torsoRepresentativeEnds r = Sym2.map Subtype.val e.val ∧
        ∀ i (hi : i ∉ ordinary) (he : Sym2.map Subtype.val e.val ∈ (S.society i).edgeSet),
          r = .inr ⟨⟨i,hi⟩,⟨_,he⟩⟩ := by
    obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective e.val
    change s(x,y) = e.val at hxy
    have hMap : Sym2.map Subtype.val e.val = s(x.val,y.val) :=
      congrArg (Sym2.map Subtype.val) hxy.symm
    by_cases hNonordinary : ∃ i ∉ ordinary, Sym2.map Subtype.val e.val ∈ (S.society i).edgeSet
    · obtain ⟨i,hi,he⟩ := hNonordinary
      refine ⟨.inr ⟨⟨i,hi⟩,⟨_,he⟩⟩,rfl,?_⟩
      intro j hj hf
      have hij : i = j := S.unique
        (SimpleGraph.Subgraph.mem_edgeSet.mp (hMap ▸ he))
        (SimpleGraph.Subgraph.mem_edgeSet.mp (hMap ▸ hf))
      subst j
      rfl
    · have hAdj : (S.torso ordinary).Adj x y :=
        (S.torso ordinary).mem_edgeSet.mp (hxy.symm ▸ e.property)
      have hOwner : ∃ i ∈ ordinary, x.val ∈ S.boundary i ∧ y.val ∈ S.boundary i := by
        rcases hAdj.2 with (h | h) | (h | h)
        · exact h
        · obtain ⟨i,hi,h⟩ := h
          exact (hNonordinary ⟨i,hi,hMap.symm ▸ h⟩).elim
        · obtain ⟨i,hi,hy,hx⟩ := h
          exact ⟨i,hi,hx,hy⟩
        · obtain ⟨i,hi,h⟩ := h
          exact (hNonordinary ⟨i,hi,hMap.symm ▸ (S.society i).symm.symm _ _ h⟩).elim
      obtain ⟨i,hi,hx,hy⟩ := hOwner
      let u : P.vertices := ⟨x.val,(P.vertex_mem x.val).mpr ⟨i,hi,hx⟩⟩
      let v : P.vertices := ⟨y.val,(P.vertex_mem y.val).mpr ⟨i,hi,hy⟩⟩
      have hne : u ≠ v := fun h => hAdj.ne (Subtype.ext (congrArg (fun z : P.vertices => z.val) h))
      obtain ⟨f,⟨_,hf⟩,_⟩ := P.each_pair u v hi hx hy hne
      refine ⟨.inl f,?_,fun j hj he => (hNonordinary ⟨j,hj,he⟩).elim⟩
      exact (congrArg (Sym2.map Subtype.val) hf).trans hMap.symm
  choose rep hEnds hPriority using hChoice
  exact ⟨rep,hEnds,hPriority⟩

/-- A drawn ordinary edge incident with a point outside all the inner
zones is the unique possible torso representative of its endpoint pair.
This preserves the original curves of the outer rims and the cleared core. -/
theorem torso_representative_eq_of_endpoint_outside [Finite V] [T2Space s.Space]
    {J : Type} {major : Set V}
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order) (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    (e : P.Edge) {x : V}
    (hx : x ∈ s((P.graph.left e).val,(P.graph.right e).val))
    (hOutside : ∀ j, P.point x ∉ inner j)
    (r : P.TorsoEdgeRepresentative)
    (hr : P.torsoRepresentativeEnds r = Sym2.map Subtype.val (P.torsoOrdinaryEdge e).val) :
    r = .inl e := by
  have atBoundary {i : I} (h : x ∈ S.boundary i) : P.point x ∈ P.disc i :=
    (P.disc_closed i).isClosed.closure_eq ▸ (P.boundary_points i ⟨x,h,rfl⟩).1
  have outside (f : P.Edge) (hf : x ∈ s((P.graph.left f).val,(P.graph.right f).val)) :
      (S.society (P.owner f)).Adj (P.graph.left f).val (P.graph.right f).val := by
    have hb : x ∈ S.boundary (P.owner f) := by
      rcases Sym2.mem_iff.mp hf with h | h
      · exact h.symm ▸ (P.ends f).1
      · exact h.symm ▸ (P.ends f).2
    have hVerts := P.ordinary_verts_eq_boundary_of_uncovered hConn hMajor hMajorA τ hOrder
      inner hFit (P.ordinary_owner f) (fun j h => hOutside j (h (atBoundary hb)))
    obtain ⟨M,hRoot⟩ := P.linked (P.owner f) (P.ordinary_owner f)
    exact linked_cell_adj_of_verts_eq_boundary hVerts M hRoot (P.ends f).1 (P.ends f).2
      (fun h => P.graph.loopless f (Subtype.ext h))
  rcases r with f | ⟨i,f⟩
  · change s((P.graph.left f).val,(P.graph.right f).val) =
      s((P.graph.left e).val,(P.graph.right e).val) at hr
    exact congrArg Sum.inl (P.eq_of_surviving_endpoints (outside f (hr.symm ▸ hx)) (outside e hx) hr)
  · change f.val = s((P.graph.left e).val,(P.graph.right e).val) at hr
    have hf : (S.society i.val).Adj (P.graph.left e).val (P.graph.right e).val :=
      SimpleGraph.Subgraph.mem_edgeSet.mp (hr ▸ f.property)
    have he : P.owner e = i.val := S.unique (outside e hx) hf
    exact (i.property (he ▸ P.ordinary_owner e)).elim

/-- All placed boundary labels, including labels of distinguished
societies, meet an ordinary arc only at its corresponding endpoints. -/
theorem point_mem_linked_edge_closure_iff [T2Space s.Space] (e : P.Edge) {x : V}
    (hx : x ∈ ⋃ i, S.boundary i) :
    P.point x ∈ closure (P.drawing.edge e).val ↔
      x ∈ s((P.graph.left e).val,(P.graph.right e).val) := by
  rw [Sym2.mem_iff]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hb : x ∈ S.boundary (P.owner e) := by
      by_cases he : P.owner e = i
      · exact he.symm ▸ hi
      have hDisc : P.point x ∈ P.disc i :=
        (P.disc_closed i).isClosed.closure_eq ▸ (P.boundary_points i ⟨x,hi,rfl⟩).1
      obtain ⟨y,hy,hyx⟩ := P.disc_inter he ⟨P.edge_inside e h,hDisc⟩
      exact P.point_injective (mem_iUnion.mpr ⟨_,hy.1⟩) hx hyx ▸ hy.1
    let v : P.vertices := ⟨x,(P.vertex_mem x).mpr ⟨P.owner e,P.ordinary_owner e,hb⟩⟩
    have hv : (P.drawing.vertex v).val ∈ closure (P.drawing.edge e).val := P.point_drawn v ▸ h
    exact ((P.drawing.incident v e).mp hv).imp
      (congrArg (fun z : P.vertices => z.val)) (congrArg (fun z : P.vertices => z.val))
  · rintro (rfl | rfl)
    · exact (P.point_drawn (P.graph.left e)).symm ▸
        (P.drawing.incident (P.graph.left e) e).mpr (Or.inl rfl)
    · exact (P.point_drawn (P.graph.right e)).symm ▸
        (P.drawing.incident (P.graph.right e) e).mpr (Or.inr rfl)

/-- An ordinary arc can touch a different society disc only at shared
boundary labels of its endpoints. -/
theorem linked_edge_closure_meets_disc [T2Space s.Space] (e : P.Edge) {i : I}
    (hi : P.owner e ≠ i) : closure (P.drawing.edge e).val ∩ P.disc i ⊆
      {P.point (P.graph.left e).val,P.point (P.graph.right e).val} := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := P.disc_inter hi ⟨P.edge_inside e hp.1,hp.2⟩
  have he := (P.point_mem_linked_edge_closure_iff e (mem_iUnion.mpr ⟨i,hx.2⟩)).mp hp.1
  exact (Sym2.mem_iff.mp he).imp (congrArg P.point) (congrArg P.point)

end Paper2.Surfaces.ApexSegregation.Placed
