module

public import Paper2.Surfaces.ArcDrawing

/-! Restricting an arc drawing preserves the original edge parametrisations. -/

@[expose] public section

namespace Paper2.Surfaces

open Set SimpleGraph

variable {s : SurfaceKind} {V : Type} {G : SimpleGraph V}

def inducedEdge (S : Set V) : (G.induce S).edgeSet ↪ G.edgeSet where
  toFun e := ⟨e.val.map Subtype.val,by
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
    change s(u,v) = e.val at he
    rw [← he]
    have hadj := e.property
    rw [← he] at hadj
    exact (show (G.induce S).Adj u v from hadj)⟩
  inj' e f he :=
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val he))

namespace ArcLayout

variable (A : ArcLayout s (fun (v : V) (e : G.edgeSet) => v ∈ e.val))

theorem induced_endpoint_mem (S : Set V) (e : (G.induce S).edgeSet) {x : V}
    (hx : x ∈ (inducedEdge S e).val) : x ∈ S := by
  obtain ⟨y,_,rfl⟩ := Sym2.mem_map.mp hx
  exact y.property

theorem induced_endpoint_iff (S : Set V) (e : (G.induce S).edgeSet) (x : S) :
    x.val ∈ (inducedEdge S e).val ↔ x ∈ e.val := by
  change x.val ∈ e.val.map Subtype.val ↔ x ∈ e.val
  rw [Sym2.mem_map]
  exact ⟨fun ⟨y,hy,h⟩ => Subtype.ext h ▸ hy,fun h => ⟨x,h,rfl⟩⟩

/-- A drawing of an induced graph whose points and arcs are restrictions
of the original ones. -/
def induce (S : Set V) : ArcLayout s (fun (v : S) (e : (G.induce S).edgeSet) => v ∈ e.val) := by
  let first (e : (G.induce S).edgeSet) : S :=
    ⟨A.first (inducedEdge S e),induced_endpoint_mem S e ((A.incident _ _).mpr (Or.inl rfl))⟩
  let last (e : (G.induce S).edgeSet) : S :=
    ⟨A.last (inducedEdge S e),induced_endpoint_mem S e ((A.incident _ _).mpr (Or.inr rfl))⟩
  let point : S ↪ s.Space := (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ V).trans A.point
  refine
    { point := point
      first := first
      last := last
      incident := ?_
      arc := fun e => A.arc (inducedEdge S e)
      continuous := fun e => A.continuous (inducedEdge S e)
      injective := fun e => A.injective (inducedEdge S e)
      at_first := fun e => A.at_first (inducedEdge S e)
      at_last := fun e => A.at_last (inducedEdge S e)
      avoids_vertices := ?_
      disjoint := fun e f h => A.disjoint (fun he => h ((inducedEdge S).injective he)) }
  · intro v e
    rw [← induced_endpoint_iff S e v,A.incident]
    change (v.val = (first e).val ∨ v.val = (last e).val) ↔ _
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  · intro e
    have hsub : range point ⊆ range A.point := by
      rintro _ ⟨v,hv⟩
      exact ⟨v.val,hv⟩
    exact (A.avoids_vertices (inducedEdge S e)).mono_right hsub

theorem induce_support_subset (S : Set V) {B : Set s.Space}
    (hV : ∀ x ∈ S, A.point x ∈ B)
    (hE : ∀ e : (G.induce S).edgeSet, range (A.arc (inducedEdge S e)) ⊆ B) :
    (A.induce S).support ⊆ B := by
  rintro _ (⟨v,rfl⟩ | hx)
  · exact hV v.val v.property
  · obtain ⟨e,he⟩ := mem_iUnion.mp hx
    exact hE e he

end ArcLayout

end Paper2.Surfaces
