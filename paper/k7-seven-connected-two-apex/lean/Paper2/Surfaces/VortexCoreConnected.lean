module

public import Paper2.Surfaces.Drawings
import GraphMinor.GM11.Walks
import GraphMinor.GM12.Section78
import GraphMinor.GM10.TangleLemmas

/-! Graph connectivity from the cellularity of a literal drawing. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph

/-- The graph of a cellular drawing on a connected closed surface is
connected whenever the drawing carries a positive-order tangle. -/
theorem SimpleDrawing.connected_of_cellular_tangle {s : SurfaceKind}
    [T2Space s.Space] [ConnectedSpace s.Space] (hS : IsClosedSurface s.Space)
    {V : Type} [Finite V] {G : SimpleGraph V} (D : SimpleDrawing s G)
    (hCell : D.drawing.IsTwoCell) (τ : RespectfulTangle D.drawing) :
    G.Connected := by
  classical
  have hPositive : 1 ≤ D.drawing.V.ncard :=
    τ.tangle.one_le.trans τ.tangle.order_le_ncard_vertexSet
  have hNonempty : D.drawing.V.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  let : Nonempty V := ⟨D.vertex.symm ⟨hNonempty.some,hNonempty.some_mem⟩⟩
  refine ⟨?_⟩
  intro a b
  by_contra hb
  let A : Set V := {x | G.Reachable a x}
  let parts (X : Set V) : Set s.Space :=
    (fun v : V => (D.vertex v).val) '' X ∪
      ⋃ e : G.edgeSet, ⋃ (_ : ∀ v ∈ e.val, v ∈ X), closure (D.edge e).val
  have hClosed (X : Set V) : IsClosed (parts X) :=
    ((X.toFinite.image _).isClosed).union
      (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hSubset (X : Set V) : parts X ⊆ D.drawing.U := by
    rintro p (hp | hp)
    · obtain ⟨v,_,rfl⟩ := hp
      exact D.drawing.V_subset_U (D.vertex v).property
    · obtain ⟨e,_,hpe⟩ := mem_iUnion₂.mp hp
      exact D.drawing.closure_subset_U (D.edge e).property hpe
  have hVerts (X : Set V) (v : V) (h : (D.vertex v).val ∈ parts X) : v ∈ X := by
    rcases h with ⟨w,hw,hEq⟩ | h
    · exact D.vertex.injective (Subtype.ext hEq) ▸ hw
    · obtain ⟨e,he,hv⟩ := mem_iUnion₂.mp h
      exact he v ((D.incident v e).mp hv)
  have hMove {u w : V} (hu : u ∈ A) (hAdj : G.Adj u w) : w ∈ A :=
    (show G.Reachable a u from hu).trans hAdj.reachable
  have hEvery (e : G.edgeSet) : (∀ v ∈ e.val, v ∈ A) ∨ (∀ v ∈ e.val, v ∈ Aᶜ) := by
    obtain ⟨⟨u,w⟩,h⟩ := e
    have he : G.Adj u w := h
    by_cases hA : u ∈ A
    · exact Or.inl (fun x hx => (Sym2.mem_iff.mp hx).elim
        (fun heq => heq.symm ▸ hA) (fun heq => heq.symm ▸ hMove hA he))
    · exact Or.inr (fun x hx => (Sym2.mem_iff.mp hx).elim
        (fun heq => heq.symm ▸ hA) (fun heq => heq.symm ▸ fun hw => hA (hMove hw he.symm)))
  have hCover : D.drawing.U = parts A ∪ parts Aᶜ := by
    refine subset_antisymm ?_ (union_subset (hSubset A) (hSubset Aᶜ))
    intro p hp
    rw [D.drawing.U_eq] at hp
    rcases hp with hp | hp
    · let x := D.vertex.symm ⟨p,hp⟩
      have hEq : (D.vertex x).val = p := congrArg Subtype.val (D.vertex.apply_symm_apply _)
      by_cases hA : x ∈ A
      · exact Or.inl (Or.inl ⟨x,hA,hEq⟩)
      · exact Or.inr (Or.inl ⟨x,hA,hEq⟩)
    · obtain ⟨f,hf,hpf⟩ := mem_iUnion₂.mp hp
      let e := D.edge.symm ⟨f,hf⟩
      have hEq : (D.edge e).val = f := congrArg Subtype.val (D.edge.apply_symm_apply _)
      rcases hEvery e with h | h
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨e,h,hEq.symm ▸ hpf⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨e,h,hEq.symm ▸ hpf⟩))
  have hDisjoint : Disjoint (parts A) (parts Aᶜ) := by
    refine Set.disjoint_left.mpr fun p h₁ h₂ => ?_
    by_cases hp : p ∈ D.drawing.V
    · let x := D.vertex.symm ⟨p,hp⟩
      have hEq : (D.vertex x).val = p := congrArg Subtype.val (D.vertex.apply_symm_apply _)
      exact hVerts Aᶜ x (hEq.symm ▸ h₂) (hVerts A x (hEq.symm ▸ h₁))
    rcases h₁ with ⟨v,_,rfl⟩ | h₁
    · exact hp (D.vertex v).property
    rcases h₂ with ⟨v,_,rfl⟩ | h₂
    · exact hp (D.vertex v).property
    obtain ⟨e,he,hpe⟩ := mem_iUnion₂.mp h₁
    obtain ⟨f,hf,hpf⟩ := mem_iUnion₂.mp h₂
    have hOpen (e : G.edgeSet) (h : p ∈ closure (D.edge e).val) : p ∈ (D.edge e).val := by
      rw [← D.drawing.closure_diff_V (D.edge e).property]
      exact ⟨h,hp⟩
    have hEq : e = f := D.edge.injective (Subtype.ext
      (D.drawing.edge_eq_of_mem (D.edge e).property (D.edge f).property (hOpen e hpe) (hOpen f hpf)))
    subst f
    obtain ⟨⟨u,w⟩,h⟩ := e
    exact hf u (Sym2.mem_mk_left u w) (he u (Sym2.mem_mk_left u w))
  have hPre : IsPreconnected D.drawing.U := GM12.isPreconnected_U_of_isTwoCell hS hCell
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed D.drawing.isClosed_U).mp hPre
      (parts A) (parts Aᶜ) (hClosed A) (hClosed Aᶜ) hCover.subset hDisjoint with h | h
  · exact hb (hVerts A b (h (D.drawing.V_subset_U (D.vertex b).property)))
  · exact hVerts Aᶜ a (h (D.drawing.V_subset_U (D.vertex a).property)) .rfl

end Paper2.Surfaces
