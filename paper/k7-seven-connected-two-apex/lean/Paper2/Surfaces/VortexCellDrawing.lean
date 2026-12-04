module

public import Paper2.Surfaces.DiscGluing
import GraphMinor.GM16.SmallBoundaryLines

/-! Draw the actual edges carried by a vortex-free cell. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set

/-- Draw edges inside a closed disc whose prescribed vertex positions
lie on its boundary and number at most three. -/
theorem exists_small_vortex_cell_drawing {s : SurfaceKind} [T2Space s.Space]
    {V E : Type} [Finite V] [Finite E] {inc : V → E → Prop}
    (point : V ↪ s.Space) {D : Set s.Space} (hD : IsClosedDisc D)
    (hBoundary : range point ⊆ discBd D) (hCard : Nat.card V ≤ 3)
    (first last : E → V) (hEnds : ∀ e, first e ≠ last e)
    (hInc : ∀ v e, inc v e ↔ v = first e ∨ v = last e) :
    ∃ R : LabelledDrawing s inc, (∀ v, (R.vertex v).val = point v) ∧
      ∀ e, (R.edge e).val ⊆ D \ discBd D := by
  let P := range point
  have hP : P.ncard ≤ 3 := by
    rw [show P = range point from rfl, ncard_range_of_injective point.injective]
    exact hCard
  obtain ⟨J,_,_,_,_,_,hJ,hJJ⟩ := GM16.exists_small_boundary_lines hD (finite_range point)
    hP hBoundary (point ∘ first) (point ∘ last) univ finite_univ
    (fun e _ => ⟨mem_range_self _,mem_range_self _,point.injective.ne (hEnds e)⟩)
  choose f hFirst hLast using fun e : E => (hJ e (mem_univ e)).1
  have hInside (e : E) : (fun t => (f e t).val) '' arcInterior ⊆ D \ discBd D := by
    rintro _ ⟨t,ht,rfl⟩
    have hx := (f e t).property
    refine ⟨(hJ e (mem_univ e)).2.1 hx,fun hB => ?_⟩
    have hOn : (f e t).val ∈ ({point (first e),point (last e)} : Set s.Space) := by
      have hBoth : (f e t).val ∈ J e ∩ discBd D := ⟨hx,hB⟩
      rw [(hJ e (mem_univ e)).2.2.2.1] at hBoth
      exact hBoth
    rcases hOn with h | h
    · have he := (f e).injective (Subtype.ext (h.trans (hFirst e).symm))
      exact ht.1.ne' (congrArg Subtype.val he)
    · have he := (f e).injective (Subtype.ext (h.trans (hLast e).symm))
      exact ht.2.ne (congrArg Subtype.val he)
  let A : ArcLayout s inc := {
    point := point
    first := first
    last := last
    incident := hInc
    arc := fun e t => (f e t).val
    continuous := fun e => continuous_subtype_val.comp (f e).continuous
    injective := fun e x y h => (f e).injective (Subtype.ext h)
    at_first := hFirst
    at_last := hLast
    avoids_vertices := fun e => Set.disjoint_left.2 (fun _ hx hp => (hInside e hx).2 (hBoundary hp))
    disjoint := by
      intro e g hne
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t,ht,rfl⟩ ⟨u,_,he⟩
      change (f g u).val = (f e t).val at he
      have hg : (f e t).val ∈ J g := by
        rw [← he]
        exact (f g u).property
      have hx : (f e t).val ∈ P := hJJ (mem_univ e) (mem_univ g) hne
        ⟨(f e t).property,hg⟩
      exact (hInside e ⟨t,ht,rfl⟩).2 (hBoundary hx) }
  exact ⟨A.toLabelledDrawing,fun _ => rfl,hInside⟩

/-- Draw the node graph of a vortex-free rendition.  Each actual edge
keeps its cell assignment, and intermediate cell vertices are omitted. -/
theorem exists_drawing_from_vortex_free_cells {s : SurfaceKind} [T2Space s.Space]
    {V E I : Type} [Finite V] [Finite E] {inc : V → E → Prop}
    (point : V ↪ s.Space) (owner : E → I) (nodes : I → Set V)
    (disc : I → Set s.Space) (hDisc : ∀ i, IsClosedDisc (disc i))
    (hDisjoint : Pairwise fun i j =>
      Disjoint (disc i \ discBd (disc i)) (disc j \ discBd (disc j)))
    (hNodes : ∀ i, (nodes i).ncard ≤ 3)
    (hBoundary : ∀ i v, v ∈ nodes i → point v ∈ discBd (disc i))
    (hOff : ∀ i v, point v ∉ disc i \ discBd (disc i))
    (first last : E → V) (hEnds : ∀ e, first e ≠ last e)
    (hInc : ∀ v e, inc v e ↔ v = first e ∨ v = last e)
    (hOwner : ∀ v e, inc v e → v ∈ nodes (owner e)) :
    ∃ R : LabelledDrawing s inc, (∀ v, (R.vertex v).val = point v) ∧
      ∀ e, (R.edge e).val ⊆ disc (owner e) \ discBd (disc (owner e)) := by
  have patch (i : I) : ∃ R : LabelledDrawing s
      (fun (v : nodes i) (e : {e // owner e = i}) => inc v.val e.val),
      (∀ v, (R.vertex v).val = point v.val) ∧
        ∀ e, (R.edge e).val ⊆ disc i \ discBd (disc i) := by
    let p : nodes i ↪ s.Space :=
      ⟨fun v => point v.val,fun _ _ h => Subtype.ext (point.injective h)⟩
    have hLocal (e : E) (he : owner e = i) (v : V) (hv : inc v e) : v ∈ nodes i := by
      rw [← he]
      exact hOwner v e hv
    let f (e : {e // owner e = i}) : nodes i :=
      ⟨first e.val,hLocal e.val e.property _ ((hInc _ _).mpr (Or.inl rfl))⟩
    let l (e : {e // owner e = i}) : nodes i :=
      ⟨last e.val,hLocal e.val e.property _ ((hInc _ _).mpr (Or.inr rfl))⟩
    refine exists_small_vortex_cell_drawing p (hDisc i) ?_ (hNodes i) f l ?_ ?_
    · rintro _ ⟨v,rfl⟩
      exact hBoundary i v.val v.property
    · exact fun e h => hEnds e.val (congrArg Subtype.val h)
    · intro v e
      rw [hInc]
      change (v.val = (f e).val ∨ v.val = (l e).val) ↔ v = f e ∨ v = l e
      exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  choose R hR hEdges using patch
  obtain ⟨S,hS,hE⟩ := glue_owned_drawings point owner nodes
    (fun i => disc i \ discBd (disc i)) hDisjoint R hR hOwner
    (fun e => ⟨first e,last e,hEnds e,(hInc _ _).mpr (Or.inl rfl),
      (hInc _ _).mpr (Or.inr rfl)⟩) hEdges (fun i v h => (hOff i v h).elim)
  refine ⟨S,hS,fun e => ?_⟩
  rw [hE e]
  exact hEdges (owner e) ⟨e,rfl⟩

end Paper2.Surfaces
