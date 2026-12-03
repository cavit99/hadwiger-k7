module

public import Paper2.Surfaces.DrawingRelabel
public import Paper2.Surfaces.InducedArcLayout
public import Paper2.Surfaces.RetainedComponent

/-! The induced component after vortex surgery retains the actual
drawing and representativity of the core. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph

/-- Restrict a labelled simple drawing, keeping the surviving vertex
points and open edge arcs. -/
theorem SimpleDrawing.exists_induced_drawing {s : SurfaceKind} [T2Space s.Space]
    {V : Type} [Finite V] {G : SimpleGraph V} (D : SimpleDrawing s G) (S : Set V) :
    ∃ R : SimpleDrawing s (G.induce S),
      (∀ x : S, (R.vertex x).val = (D.vertex x.val).val) ∧
      ∀ e : (G.induce S).edgeSet, (R.edge e).val = (D.edge (inducedEdge S e)).val := by
  obtain ⟨A,hV,hE⟩ := D.exists_arcLayout fun e => by
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
    change s(u,v) = e.val at he
    have ha := e.property
    rw [← he] at ha
    exact ⟨u,v,(show G.Adj u v from ha).ne,he ▸ Sym2.mem_mk_left ..,he ▸ Sym2.mem_mk_right ..⟩
  exact ⟨(A.induce S).toLabelledDrawing,fun x => hV x.val,fun e => hE (inducedEdge S e)⟩

namespace VortexCutResult

variable {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G}
  {s : SurfaceKind} [T2Space s.Space] {A₀ : Set V} {a u b h : ℕ}
  (D : VortexCutResult T s A₀ a u b h)

/-- The drawn induced component keeps all vertices and open edge arcs of
the core. Its exceptional neighbours outside the component are still
controlled by the original contacts and apices. -/
theorem exists_retained_drawing :
    ∃ (S : Set V) (F : SimpleDrawing s (G.induce S)), S ⊆ D.W ∧ D.core.vertices ⊆ S ∧
      (G.induce S).Connected ∧ Disjoint D.A₁ S ∧ D.core.drawing.drawing.IsSubdrawing F.drawing ∧
      FaceWidthAtLeast F.drawing h ∧
      ∀ x ∈ S, x ∉ D.contacts → ∀ y, G.Adj x y → y ∈ S ∪ D.A₁ := by
  obtain ⟨S,hS,hcore,hconn,hdis,hneigh⟩ := D.exists_retained_component
  let S' := {x : D.W | x.val ∈ S}
  obtain ⟨P,hP,hE⟩ := D.embedding.exists_induced_drawing S'
  let j : S ≃ S' :=
    { toFun := fun x => ⟨⟨x.val,hS x.property⟩,x.property⟩
      invFun := fun x => ⟨x.val.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let iso : G.induce S ≃g (G.induce D.W).induce S' := ⟨j,Iff.rfl⟩
  let F := P.relabel iso
  have hsub : D.core.drawing.drawing.IsSubdrawing F.drawing := by
    change D.core.drawing.drawing.IsSubdrawing P.drawing
    constructor
    · intro p hp
      obtain ⟨x,hx⟩ := D.core.drawing.vertex.surjective ⟨p,hp⟩
      let x' : S' := ⟨⟨x.val,D.core_subset x.property⟩,hcore x.property⟩
      have hx' : (D.core.drawing.vertex x).val = p := congrArg Subtype.val hx
      have he : (P.vertex x').val = p :=
        (hP x').trans ((D.same_vertices x).trans hx')
      exact he ▸ (P.vertex x').property
    · intro e he
      obtain ⟨f,hf⟩ := D.core.drawing.edge.surjective ⟨e,he⟩
      obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective f.val
      change s(x,y) = f.val at hxy
      have hadj : D.core.graph.Adj x y := by
        change s(x,y) ∈ D.core.graph.edgeSet
        rw [hxy]
        exact f.property
      let x' : S' := ⟨⟨x.val,D.core_subset x.property⟩,hcore x.property⟩
      let y' : S' := ⟨⟨y.val,D.core_subset y.property⟩,hcore y.property⟩
      let e' : ((G.induce D.W).induce S').edgeSet := ⟨s(x',y'),D.core.literal hadj⟩
      have hf' : (D.core.drawing.edge f).val = e := congrArg Subtype.val hf
      have hE' : (P.edge e').val = e := by
        rw [hE e']
        change (D.embedding.edge ⟨s(x'.val,y'.val),D.core.literal hadj⟩).val = e
        rw [D.same_edges x y hadj,show (⟨s(x,y),hadj⟩ : D.core.graph.edgeSet) = f from Subtype.ext hxy]
        exact hf'
      exact hE' ▸ (P.edge e').property
  exact ⟨S,F,hS,hcore,hconn,hdis,hsub,
    faceWidth_of_subdrawing hsub (D.respectful.faceWidth D.order_bound),hneigh⟩

end VortexCutResult

end Paper2.Surfaces
