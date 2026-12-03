module

public import Paper2.Surfaces.VortexCore

/-! The connected induced graph containing the core after the vortex cuts. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph

/-- Adding literal vertices and edges to a drawing preserves its lower
bound on representativity. -/
theorem faceWidth_of_subdrawing {s : SurfaceKind} {Q D : Drawing s.Space} {h : ℕ}
    (hsub : Q.IsSubdrawing D) (hQ : FaceWidthAtLeast Q h) : FaceWidthAtLeast D h := by
  intro γ hγ hnormal hcard
  apply hQ γ hγ
  · rintro x ⟨hxγ,hxQ⟩
    by_contra hn
    let U := Q.U \ Q.V
    have hx : x ∈ U := ⟨hxQ,hn⟩
    let C := pathComponentIn U x
    have hxC : x ∈ C := mem_pathComponentIn_self hx
    have hC : C ∈ Q.E :=
      ⟨⟨x,hxC⟩,pathComponentIn_subset,isPathConnected_pathComponentIn hx,
        fun _ hsub' hconn hcontain =>
          (hconn.subset_pathComponentIn (hcontain hxC) hsub').antisymm hcontain⟩
    have hd := (hsub.2 hC).2.1 hxC
    exact hd.2 (hnormal ⟨hxγ,hd.1⟩)
  · exact (ncard_le_ncard (inter_subset_inter_right γ hsub.1)
      ((D.finite_V).subset inter_subset_right)).trans_lt hcard

namespace VortexCutResult

variable {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G}
  {s : SurfaceKind} {A₀ : Set V} {a u b h : ℕ} (D : VortexCutResult T s A₀ a u b h)

/-- Core incidence witnesses persist as the very same open edges and
vertex points in the induced drawing. -/
theorem core_isSubdrawing :
    D.core.drawing.drawing.IsSubdrawing D.embedding.drawing := by
  constructor
  · intro p hp
    obtain ⟨x,hx⟩ := D.core.drawing.vertex.surjective ⟨p,hp⟩
    have hx' : (D.core.drawing.vertex x).val = p := congrArg Subtype.val hx
    rw [← hx', ← D.same_vertices x]
    exact (D.embedding.vertex _).property
  · intro e he
    obtain ⟨f,hf⟩ := D.core.drawing.edge.surjective ⟨e,he⟩
    obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective f.val
    change s(x,y) = f.val at hxy
    have hadj : D.core.graph.Adj x y := by
      change s(x,y) ∈ D.core.graph.edgeSet
      rw [hxy]
      exact f.property
    have hEq : (⟨s(x,y),hadj⟩ : D.core.graph.edgeSet) = f := Subtype.ext hxy
    have hf' : (D.core.drawing.edge f).val = e := congrArg Subtype.val hf
    rw [← hf', ← hEq, ← D.same_edges x y hadj]
    exact (D.embedding.edge _).property

theorem faceWidth_retained : FaceWidthAtLeast D.embedding.drawing h :=
  faceWidth_of_subdrawing D.core_isSubdrawing (D.respectful.faceWidth D.order_bound)

/-- The retained component containing the core has the necessary
incidence control for Proposition 3.6. Away from the surviving
contacts, all neighbours are in that component or among the apices. -/
theorem exists_retained_component :
    ∃ S : Set V, S ⊆ D.W ∧ D.core.vertices ⊆ S ∧ (G.induce S).Connected ∧
      Disjoint D.A₁ S ∧ ∀ x ∈ S, x ∉ D.contacts → ∀ y, G.Adj x y → y ∈ S ∪ D.A₁ := by
  let H := G.induce D.W
  obtain ⟨x⟩ := D.connected.nonempty
  let j : D.core.graph →g H :=
    ⟨fun v => ⟨v.val,D.core_subset v.property⟩,fun e => D.core.literal e⟩
  let c := H.connectedComponentMk (j x)
  let S := (Subtype.val : D.W → V) '' c.supp
  have hS : S ⊆ D.W := fun _ ⟨v,_,he⟩ => he ▸ v.property
  have hcore : D.core.vertices ⊆ S := by
    intro v hv
    let vz : D.core.vertices := ⟨v,hv⟩
    refine ⟨j vz,?_ ,rfl⟩
    exact ConnectedComponent.eq.mpr ((D.connected.preconnected vz x).map j)
  have conn : (G.induce S).Connected := by
    let f : c.toSimpleGraph →g G.induce S :=
      ⟨fun v => ⟨v.val.val,v.val,v.property,rfl⟩,id⟩
    refine c.connected_toSimpleGraph.map f ?_
    rintro ⟨v,w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,rfl⟩
  refine ⟨S,hS,hcore,conn,D.disjoint.mono_right hS,?_⟩
  rintro x ⟨w,hw,rfl⟩ hx y hxy
  by_cases hy : y ∈ D.W
  · let wy : D.W := ⟨y,hy⟩
    have h : H.Adj w wy := hxy
    exact Or.inl ⟨wy,(c.mem_supp_congr_adj h).mp hw,rfl⟩
  · exact Or.inr (by
      by_contra hn
      exact hx (D.contacts_cover w.val w.property y (fun h => h.elim hy hn) hxy))

end VortexCutResult

end Paper2.Surfaces
