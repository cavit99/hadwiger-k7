module

public import Paper2.Surfaces.KleinSplitCorners
public import Paper2.Surfaces.ArcDrawing
public import GraphMinor.GM11.Corners
import GraphMinor.Surface.DiscGrow

/-! Identify the drawing's geometric rotation with the labelled
neighbours and facial circuits used in a conforming split. -/

public section

namespace Paper2.Surfaces.HegdeThomas

open GraphMinor GM11 Surface Set SimpleGraph Topology

private theorem face_region {s : SurfaceKind} [T2Space s.Space] {V : Type}
    {G : SimpleGraph V} {D : Disks G} (F : FacialDrawing s G D) (C : D) :
    F.face C ∈ F.drawing.drawing.R := by
  have hPre : IsPreconnected (F.face C) :=
    F.disc_interior C ▸ (F.closed_disc C).isPreconnected_discInt
  have hSub : F.face C ⊆ F.drawing.drawing.Uᶜ := fun _ hx =>
    fun hy => Set.disjoint_left.mp (F.off_support C) hy hx
  obtain ⟨p,hp⟩ : (F.face C).Nonempty :=
    F.disc_interior C ▸ (F.closed_disc C).nonempty_discInt
  have heq : connectedComponentIn F.drawing.drawing.Uᶜ p = F.face C := by
    refine subset_antisymm ?_ (hPre.subset_connectedComponentIn hp hSub)
    let other := ⋃ (C' : D) (_ : C' ≠ C), F.face C'
    have hOther : IsOpen other := isOpen_iUnion fun C' => isOpen_iUnion fun _ => F.isOpen C'
    have hAll : F.drawing.drawing.Uᶜ ⊆ F.face C ∪ other := by
      rw [F.covers]
      intro x hx
      obtain ⟨A,hA⟩ := mem_iUnion.mp hx
      by_cases he : A = C
      · exact Or.inl (he ▸ hA)
      · exact Or.inr (mem_iUnion₂.mpr ⟨A,he,hA⟩)
    have hDisj : Disjoint (F.face C) other := by
      refine Set.disjoint_left.mpr fun x hx ho => ?_
      obtain ⟨A,hne,hA⟩ := mem_iUnion₂.mp ho
      exact Set.disjoint_left.mp (F.disjoint_faces hne.symm) hx hA
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (F.isOpen C) hOther hDisj ((connectedComponentIn_subset _ _).trans hAll)
      ⟨p,mem_connectedComponentIn (hSub hp),hp⟩
  apply (mem_R_iff _).mpr
  exact ⟨p,hSub hp,by simpa only [compl_eq_univ_sdiff] using heq.symm⟩

/-- Every facial edge at a corner belongs to that face's labelled circuit. -/
private theorem edge_mem_face_of_subset_closure {s : SurfaceKind} [T2Space s.Space]
    {V : Type} {G : SimpleGraph V} {D : Disks G} (F : FacialDrawing s G D)
    (C : D) (e : G.edgeSet) (h : (F.drawing.edge e).val ⊆ closure (F.face C)) :
    e.val ∈ C.val.edgeSet := by
  let q := F.drawing.drawing
  obtain ⟨x,hx⟩ := (F.drawing.edge e).property.2.2.1.nonempty
  have hxU := ((F.drawing.edge e).property.2.1 hx).1
  have hxV := ((F.drawing.edge e).property.2.1 hx).2
  have hxR := h hx
  have hxB : x ∈ discBd (closure (F.face C)) := by
    by_contra hnot
    have hF := (F.disc_interior C).subset ⟨hxR,hnot⟩
    exact Set.disjoint_left.mp (F.off_support C) hxU hF
  rw [F.boundary] at hxB
  obtain ⟨f,hf,hxF⟩ := mem_iUnion₂.mp hxB
  have hxOpen : x ∈ (F.drawing.edge f).val := by
    exact (q.closure_diff_V (F.drawing.edge f).property).subset ⟨hxF,hxV⟩
  have hef : (F.drawing.edge e).val = (F.drawing.edge f).val :=
    q.edge_eq_of_mem (F.drawing.edge e).property (F.drawing.edge f).property hx hxOpen
  have : e = f := F.drawing.edge.injective (Subtype.ext hef)
  exact this.symm ▸ hf

/-- The geometric corner map has precisely the labelled faces incident
with the vertex, and identifies the two changes of split side. -/
theorem Split.two_changes_of_drawn_corners {s : SurfaceKind} [T2Space s.Space]
    {V : Type} [Finite V] {G : SimpleGraph V} {v : V} {S : Split G v}
    {D : Disks G} (F : FacialDrawing s G D) (hS : S.Conforming D)
    {γ : Set s.Space → unitInterval → s.Space}
    {next : halfEdges F.drawing.drawing γ (F.drawing.vertex v).val →
      halfEdges F.drawing.drawing γ (F.drawing.vertex v).val}
    {ρ : halfEdges F.drawing.drawing γ (F.drawing.vertex v).val → Set s.Space}
    (hCorners : IsCorners F.drawing.drawing γ (F.drawing.vertex v).val next ρ)
    (hNext : ∀ k, next k ≠ k)
    (q : halfEdges F.drawing.drawing γ (F.drawing.vertex v).val ≃ G.neighborSet v)
    (hEdge : ∀ k, (F.drawing.edge ⟨s(v,(q k).val),(q k).property⟩).val = k.val.1) :
    ∃ face : _ → D, (∀ k, F.face (face k) = ρ k) ∧ Function.Injective face ∧
      ∃ a b, a ≠ b ∧
        ∀ k, (¬ ((q k).val ∈ S.first ↔ (q (next k)).val ∈ S.first)) ↔ k = a ∨ k = b := by
  classical
  have hExists (k) : ∃ C : D, F.face C = ρ k := by
    let P := F.drawing.drawing
    obtain ⟨x,hx⟩ := region_nonempty (hCorners.region k)
    have hxU : x ∈ P.Uᶜ := region_subset (hCorners.region k) hx
    obtain ⟨C,hC⟩ := mem_iUnion.mp (F.covers.subset hxU)
    exact ⟨C, region_eq_of_mem (face_region F C) (hCorners.region k) hC hx⟩
  choose face hFace using hExists
  have hAdj (k) :
      (face k).val.Adj v (q k).val ∧ (face k).val.Adj v (q (next k)).val := by
    let : Finite (halfEdges F.drawing.drawing γ (F.drawing.vertex v).val) :=
      (finite_halfEdges _ _ _).to_subtype
    have hn : Function.Surjective next := Finite.surjective_of_injective hCorners.inj
    obtain ⟨j,hj⟩ := hn k
    constructor
    · apply edge_mem_face_of_subset_closure F (face k) ⟨s(v,(q k).val),(q k).property⟩
      rw [hEdge,hFace,← hj]
      exact hCorners.right j
    · apply edge_mem_face_of_subset_closure F (face k) ⟨s(v,(q (next k)).val),(q (next k)).property⟩
      rw [hEdge,hFace]
      exact hCorners.left k
  have hAll (C : D) (hv : v ∈ C.val.verts) : C ∈ range face := by
    obtain ⟨p,W,hW,he⟩ := F.circuit C C.property
    rw [← he] at hv
    obtain ⟨e,he',hvE⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hW.not_nil).mp
      (W.mem_verts_toSubgraph.mp hv)
    let e' : G.edgeSet := ⟨e,W.edges_subset_edgeSet he'⟩
    have hp : (F.drawing.vertex v).val ∈ closure (F.face C) := by
      refine Surface.discBd_subset _ (F.boundary C |>.symm.subset ?_)
      exact mem_iUnion₂.mpr ⟨e',he ▸ W.mem_edges_toSubgraph.mpr he',
        (F.drawing.incident v e').mpr hvE⟩
    obtain ⟨k,hk⟩ := hCorners.all (F.face C) (face_region F C) hp
    refine ⟨k,?_⟩
    by_contra hne
    have h : Disjoint (F.face (face k)) (F.face C) := F.disjoint_faces hne
    rw [hFace k,← hk] at h
    obtain ⟨x,hx⟩ := region_nonempty (face_region F C)
    exact Set.disjoint_left.mp h hx hx
  exact ⟨face,hFace,S.two_change_corners hS F.circuit q hNext hCorners.reach face hAdj hAll⟩

end Paper2.Surfaces.HegdeThomas
