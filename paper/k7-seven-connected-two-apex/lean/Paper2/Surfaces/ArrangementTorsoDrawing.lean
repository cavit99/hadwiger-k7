module

public import Paper2.Surfaces.ArrangementTorsoContacts
public import Paper2.Surfaces.TWVortexDrawing
import GraphMinor.GM14.DiscSlope
import GraphMinor.Surface.ArcTools
import GraphMinor.Surface.PlaneOrientation

/-! Draw the linked-cell torso in the placed arrangement. Its ordinary
edges use their chosen linked arcs. Its distinguished societies are drawn
independently in their existing discs, with all boundary labels fixed. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation

open GraphMinor Surface SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}

/-- The original labels embed a distinguished society in the torso. -/
def societyToTorso (i : {i : I // i ∉ ordinary}) :
    (S.society i.val).coe →g S.torso ordinary :=
  ⟨fun x => ⟨x.val,S.society_subset_torsoVertices ordinary i.property x.property⟩,
    fun {_ _} h => ⟨fun he => ((S.society i.val).adj_sub h).ne
      (congrArg (fun z : S.torsoVertices ordinary => z.val) he),
      Or.inl (Or.inr ⟨i.val,i.property,h⟩)⟩⟩

namespace Placed

variable (P : S.Placed ordinary s)

private abbrev Distinguished := {i : I // i ∉ ordinary}

private theorem boundary_in_disc [T2Space s.Space] {i : I} {x : V}
    (hx : x ∈ S.boundary i) : P.point x ∈ P.disc i :=
  (P.disc_closed i).isClosed.closure_eq ▸ (P.boundary_points i ⟨x,hx,rfl⟩).1

private theorem exists_torso_positions [T2Space s.Space]
    (hS : IsClosedSurface s.Space)
    (D : ∀ i : Distinguished (ordinary := ordinary), TWCrossingDrawing s.Space (S.society i.val).coe)
    (hSupport : ∀ i, (D i).support ⊆ P.disc i.val)
    (hOn : ∀ i (x : (S.society i.val).verts), x.val ∈ S.boundary i.val →
      (D i).point x = P.point x.val)
    (hRim : ∀ i (x : (S.society i.val).verts),
      (D i).point x ∈ discBd (P.disc i.val) ↔ x.val ∈ S.boundary i.val) :
    ∃ p : S.torsoVertices ordinary ↪ s.Space,
      (∀ x : S.torsoVertices ordinary, x.val ∈ ⋃ i, S.boundary i → p x = P.point x.val) ∧
      (∀ (i : Distinguished (ordinary := ordinary)) (x : (S.society i.val).verts),
        p (societyToTorso (S := S) i x) = (D i).point x) ∧
      (∀ i (x : S.torsoVertices ordinary), p x ∈ P.disc i ↔ x.val ∈ (S.society i).verts) := by
  classical
  let X := S.torsoVertices ordinary
  let B := ⋃ i, S.boundary i
  have hOwned (x : X) (h : x.val ∉ B) :
      ∃ i : Distinguished (ordinary := ordinary), x.val ∈ (S.society i.val).verts := by
    rcases x.property with hx | hx
    · exact (h hx).elim
    · exact mem_iUnion.mp hx
  let owner (x : X) (h : x.val ∉ B) := (hOwned x h).choose
  let p (x : X) : s.Space := if h : x.val ∈ B then P.point x.val else
    (D (owner x h)).point ⟨x.val,(hOwned x h).choose_spec⟩
  have hPBoundary (x : X) (hx : x.val ∈ B) : p x = P.point x.val := dite_eq_left hx
  have hPSociety (i : Distinguished (ordinary := ordinary)) (x : (S.society i.val).verts) :
      p (societyToTorso (S := S) i x) = (D i).point x := by
    let y : X := societyToTorso (S := S) i x
    change p y = (D i).point x
    by_cases hy : y.val ∈ B
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      have hb : x.val ∈ S.boundary i.val := by
        by_cases he : i.val = j
        · exact he.symm ▸ hj
        · exact S.shared he ⟨x.property,S.boundary_subset j hj⟩
      exact (hPBoundary y hy).trans (hOn i x hb).symm
    · have he : owner y hy = i := by
        apply Subtype.ext
        by_contra hn
        exact hy (mem_iUnion.mpr ⟨_,S.shared hn ⟨(hOwned y hy).choose_spec,x.property⟩⟩)
      have hSame (j k : Distinguished (ordinary := ordinary)) (h : j = k)
          (a : (S.society j.val).verts) (b : (S.society k.val).verts) (hab : a.val = b.val) :
          (D j).point a = (D k).point b := by
        subst k
        exact congrArg (D j).point (Subtype.ext hab)
      exact (show p y = (D (owner y hy)).point ⟨y.val,(hOwned y hy).choose_spec⟩ from dite_eq_right hy).trans
        (hSame _ _ he _ x rfl)
  have hDPoint (i : Distinguished (ordinary := ordinary)) (x : (S.society i.val).verts) :
      (D i).point x ∈ P.disc i.val := hSupport i (Or.inl (mem_range_self x))
  have hPDisc (i : I) (x : X) : p x ∈ P.disc i ↔ x.val ∈ (S.society i).verts := by
    by_cases hx : x.val ∈ B
    · rw [hPBoundary x hx]
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have hDj := P.boundary_in_disc hj
      constructor
      · intro hDi
        by_cases hij : i = j
        · exact hij.symm ▸ S.boundary_subset j hj
        · obtain ⟨y,hy,hyp⟩ := P.disc_inter hij ⟨hDi,hDj⟩
          have hyx := P.point_injective (mem_iUnion.mpr ⟨i,hy.1⟩) hx hyp
          exact S.boundary_subset i (hyx ▸ hy.1)
      · intro hi
        by_cases hij : i = j
        · exact hij.symm ▸ hDj
        · exact P.boundary_in_disc (S.shared hij ⟨hi,S.boundary_subset j hj⟩)
    · let j := owner x hx
      let y : (S.society j.val).verts := ⟨x.val,(hOwned x hx).choose_spec⟩
      have hp : p x = (D j).point y := dite_eq_right hx
      constructor
      · intro hi
        by_cases hij : j.val = i
        · exact hij ▸ y.property
        · obtain ⟨z,hz,hzp⟩ := P.disc_inter hij ⟨hp.symm ▸ hDPoint j y,hi⟩
          have hBd : P.point z ∈ discBd (P.disc j.val) := by
            rw [← GM14.IsClosedDisc.frontier_eq_discBd hS (P.disc_closed j.val),
              ← Surface.subBd_eq_frontier]
            exact P.boundary_points j.val ⟨z,hz.1,rfl⟩
          exact (hx (mem_iUnion.mpr ⟨j.val,(hRim j y).mp ((hzp.trans hp) ▸ hBd)⟩)).elim
      · intro hi
        have hij : j.val = i := by
          by_contra hn
          exact hx (mem_iUnion.mpr ⟨j.val,S.shared hn ⟨y.property,hi⟩⟩)
        exact hij ▸ (hp.symm ▸ hDPoint j y)
  refine ⟨⟨p,?_⟩,hPBoundary,hPSociety,hPDisc⟩
  intro x y hxy
  by_cases hx : x.val ∈ B
  · by_cases hy : y.val ∈ B
    · exact Subtype.ext (P.point_injective hx hy
        ((hPBoundary x hx).symm.trans (hxy.trans (hPBoundary y hy))))
    · let j := owner y hy
      let v : (S.society j.val).verts := ⟨y.val,(hOwned y hy).choose_spec⟩
      have hPy : p y = (D j).point v := dite_eq_right hy
      let u : (S.society j.val).verts := ⟨x.val,(hPDisc j.val x).mp (hxy.symm ▸ hPy.symm ▸ hDPoint j v)⟩
      exact Subtype.ext (congrArg (fun z : (S.society j.val).verts => z.val) ((D j).point.injective
        ((hPSociety j u).symm.trans (hxy.trans hPy))))
  · let j := owner x hx
    let u : (S.society j.val).verts := ⟨x.val,(hOwned x hx).choose_spec⟩
    have hPx : p x = (D j).point u := dite_eq_right hx
    let v : (S.society j.val).verts := ⟨y.val,(hPDisc j.val y).mp (hxy ▸ hPx.symm ▸ hDPoint j u)⟩
    exact Subtype.ext (congrArg (fun z : (S.society j.val).verts => z.val) ((D j).point.injective
      (hPx.symm.trans (hxy.trans (hPSociety j v)))))

private theorem linked_line (e : P.Edge) : IsLineWithEnds (closure (P.drawing.edge e).val)
    (P.point (P.graph.left e).val) (P.point (P.graph.right e).val) := by
  let u := P.drawing.vertex (P.graph.left e)
  let v := P.drawing.vertex (P.graph.right e)
  rw [P.point_drawn,P.point_drawn]
  change IsLineWithEnds (closure (P.drawing.edge e).val) u.val v.val
  have hu : u.val ∈ closure (P.drawing.edge e).val ∩ P.drawing.drawing.V :=
    ⟨(P.drawing.incident (P.graph.left e) e).mpr (Or.inl rfl),u.property⟩
  have hv : v.val ∈ closure (P.drawing.edge e).val ∩ P.drawing.drawing.V :=
    ⟨(P.drawing.incident (P.graph.right e) e).mpr (Or.inr rfl),v.property⟩
  have hne : u.val ≠ v.val := fun h => P.graph.loopless e (P.drawing.vertex.injective (Subtype.ext h))
  rcases P.drawing.drawing.edge_cond (P.drawing.edge e).val (P.drawing.edge e).property with
    ⟨a,b,_,h,hLine⟩ | ⟨a,h,_⟩
  · have hU : u.val ∈ ({a,b} : Set s.Space) := h ▸ hu
    have hV : v.val ∈ ({a,b} : Set s.Space) := h ▸ hv
    have hp : s(a,b) = s(u.val,v.val) := (Sym2.mem_and_mem_iff hne).mp
      ⟨Sym2.mem_iff.mpr hU,Sym2.mem_iff.mpr hV⟩
    rcases Sym2.eq_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ha ▸ hb ▸ hLine
    · exact ha ▸ hb ▸ hLine.symm
  · have hU : u.val = a := mem_singleton_iff.mp (h ▸ hu)
    have hV : v.val = a := mem_singleton_iff.mp (h ▸ hv)
    exact (hne (hU.trans hV.symm)).elim

private theorem exists_society_edge (i : Distinguished (ordinary := ordinary))
    (e : (S.society i.val).edgeSet) :
    ∃ f : (S.society i.val).coe.edgeSet, Sym2.map Subtype.val f.val = e.val := by
  have h : e.val ∈ Sym2.map (Subtype.val : (S.society i.val).verts → V) '' (S.society i.val).coe.edgeSet :=
    Eq.mpr (congrArg (fun t : Set (Sym2 V) => e.val ∈ t) (Subgraph.image_coe_edgeSet_coe _)) e.property
  obtain ⟨f,hf,he⟩ := h
  exact ⟨⟨f,hf⟩,he⟩

/-- The torso is positioned with its chosen ordinary arcs and with
each distinguished society drawn in its own disc. -/
structure TorsoCrossingDrawing where
  drawing : TWCrossingDrawing s.Space (S.torso ordinary)
  society : ∀ i : {i : I // i ∉ ordinary}, TWCrossingDrawing s.Space (S.society i.val).coe
  representative : (S.torso ordinary).edgeSet → P.TorsoEdgeRepresentative
  ends : ∀ e, P.torsoRepresentativeEnds (representative e) = Sym2.map Subtype.val e.val
  boundary_position : ∀ x : S.torsoVertices ordinary, x.val ∈ ⋃ i, S.boundary i →
    drawing.point x = P.point x.val
  disc_vertices : ∀ i (x : S.torsoVertices ordinary),
    drawing.point x ∈ P.disc i ↔ x.val ∈ (S.society i).verts
  society_position : ∀ i x, drawing.point (societyToTorso (S := S) i x) = (society i).point x
  society_support : ∀ i, (society i).support ⊆ P.disc i.val
  society_boundary : ∀ i (x : (S.society i.val).verts),
    (society i).point x ∈ discBd (P.disc i.val) ↔ x.val ∈ S.boundary i.val
  society_open_edges : ∀ i e, (society i).line e \ range (society i).point ⊆ discInt (P.disc i.val)
  ordinary_line : ∀ e f, representative e = .inl f → drawing.line e = closure (P.drawing.edge f).val
  society_line : ∀ i e, drawing.line ((societyToTorso (S := S) i).mapEdgeSet e) = (society i).line e

/-- Draw the torso by keeping one chosen linked arc per ordinary edge
and drawing the actual distinguished edges inside their owner discs. -/
theorem exists_torso_crossing_drawing [Finite V] [T2Space s.Space] (hS : IsClosedSurface s.Space) :
    Nonempty P.TorsoCrossingDrawing := by
  classical
  let X := S.torsoVertices ordinary
  let H := S.torso ordinary
  let B := ⋃ i, S.boundary i
  let J := Distinguished (ordinary := ordinary)
  have hSociety (i : J) :
      ∃ D : TWCrossingDrawing s.Space (S.society i.val).coe,
        D.support ⊆ P.disc i.val ∧
        (∀ x : (S.society i.val).verts, x.val ∈ S.boundary i.val → D.point x = P.point x.val) ∧
        (∀ x : (S.society i.val).verts, D.point x ∈ discBd (P.disc i.val) ↔ x.val ∈ S.boundary i.val) ∧
        ∀ e, D.line e \ range D.point ⊆ discInt (P.disc i.val) := by
    let K : Set (S.society i.val).verts := {x | x.val ∈ S.boundary i.val}
    apply TWCrossingDrawing.exists_in_disc hS (P.disc_closed i.val)
      (B := K) (fun x : (S.society i.val).verts => P.point x.val)
    · intro x hx y hy he
      exact Subtype.ext (P.point_injective (mem_iUnion.mpr ⟨i.val,hx⟩)
        (mem_iUnion.mpr ⟨i.val,hy⟩) he)
    · intro x hx
      change P.point x.val ∈ discBd (P.disc i.val)
      rw [← GM14.IsClosedDisc.frontier_eq_discBd hS (P.disc_closed i.val),
        ← Surface.subBd_eq_frontier]
      exact P.boundary_points i.val ⟨x.val,hx,rfl⟩
  choose D hSupport hOn hRim hOpen using hSociety
  obtain ⟨p,hPB,hPS,hPD⟩ := P.exists_torso_positions hS D hSupport hOn hRim
  obtain ⟨rep,hLabels,hPriority⟩ := P.exists_torso_edge_representatives
  choose localEdge hLocal using fun i : J => fun e : (S.society i.val).edgeSet => exists_society_edge i e
  let ordLeft (f : P.Edge) : X := ⟨(P.graph.left f).val,
    S.boundary_subset_torsoVertices ordinary (P.owner f) (P.ends f).1⟩
  let ordRight (f : P.Edge) : X := ⟨(P.graph.right f).val,
    S.boundary_subset_torsoVertices ordinary (P.owner f) (P.ends f).2⟩
  have hLeft (f : P.Edge) : p (ordLeft f) = P.point (P.graph.left f).val :=
    hPB _ (mem_iUnion.mpr ⟨P.owner f,(P.ends f).1⟩)
  have hRight (f : P.Edge) : p (ordRight f) = P.point (P.graph.right f).val :=
    hPB _ (mem_iUnion.mpr ⟨P.owner f,(P.ends f).2⟩)
  have hOrdPair {e : H.edgeSet} {f : P.Edge} (he : rep e = .inl f) : e.val = s(ordLeft f,ordRight f) :=
    Sym2.map.injective Subtype.val_injective ((hLabels e).symm.trans (congrArg P.torsoRepresentativeEnds he))
  let inc (i : J) := societyToTorso (S := S) i
  have hLocalPair {e : H.edgeSet} {i : J} {f : (S.society i.val).edgeSet}
      (he : rep e = .inr ⟨i,f⟩) : Sym2.map (inc i) (localEdge i f).val = e.val := by
    apply Sym2.map.injective Subtype.val_injective
    rw [Sym2.map_map]
    change Sym2.map Subtype.val (localEdge i f).val = Sym2.map Subtype.val e.val
    exact (hLocal i f).trans ((congrArg P.torsoRepresentativeEnds he).symm.trans (hLabels e))
  let line (e : H.edgeSet) : Set s.Space := match rep e with
    | .inl f => closure (P.drawing.edge f).val
    | .inr ⟨i,f⟩ => (D i).line (localEdge i f)
  have hOrdLine {e : H.edgeSet} {f : P.Edge} (he : rep e = .inl f) : line e =
      closure (P.drawing.edge f).val := by simp only [line,he]
  have hLocalLine {e : H.edgeSet} {i : J} {f : (S.society i.val).edgeSet}
      (he : rep e = .inr ⟨i,f⟩) : line e = (D i).line (localEdge i f) := by simp only [line,he]
  have hLocInside (i : J) (f : (S.society i.val).coe.edgeSet) :
      (D i).line f ⊆ P.disc i.val := fun _ hx => hSupport i (Or.inr (mem_iUnion.mpr ⟨f,hx⟩))
  have hOrdDisc (f : P.Edge) (i : J) :
      closure (P.drawing.edge f).val ∩ P.disc i.val ⊆ {p (ordLeft f),p (ordRight f)} := by
    rw [hLeft,hRight]
    exact P.linked_edge_closure_meets_disc f (fun h => i.property (h ▸ P.ordinary_owner f))
  have hOrdVertices (f : P.Edge) (x : X) :
      p x ∈ closure (P.drawing.edge f).val ↔ x ∈ s(ordLeft f,ordRight f) := by
    by_cases hx : x.val ∈ B
    · rw [hPB x hx,P.point_mem_linked_edge_closure_iff f hx,Sym2.mem_iff,Sym2.mem_iff]
      exact or_congr
        ⟨fun h => Subtype.ext h,congrArg (fun z : X => z.val)⟩
        ⟨fun h => Subtype.ext h,congrArg (fun z : X => z.val)⟩
    · have hxL : x ≠ ordLeft f := fun h => hx
        (h.symm ▸ mem_iUnion.mpr ⟨P.owner f,(P.ends f).1⟩)
      have hxR : x ≠ ordRight f := fun h => hx
        (h.symm ▸ mem_iUnion.mpr ⟨P.owner f,(P.ends f).2⟩)
      have hDisk : ∃ i : J, p x ∈ P.disc i.val := by
        rcases x.property with hx' | hx'
        · exact (hx hx').elim
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
          exact ⟨i,(hPD i.val x).mpr hi⟩
      obtain ⟨i,hi⟩ := hDisk
      exact iff_of_false (fun h => (hOrdDisc f i ⟨h,hi⟩).elim
        (fun h => hxL (p.injective h)) (fun h => hxR (p.injective h)))
        (fun h => (Sym2.mem_iff.mp h).elim hxL hxR)
  have hLocVertices (i : J) (f : (S.society i.val).coe.edgeSet) (x : X) :
      p x ∈ (D i).line f ↔ x ∈ Sym2.map (inc i) f.val := by
    constructor
    · intro hx
      let y : (S.society i.val).verts := ⟨x.val,(hPD i.val x).mp (hLocInside i f hx)⟩
      have hy : inc i y = x := Subtype.ext rfl
      have hPoint : (D i).point y = p x := (hPS i y).symm.trans (congrArg p hy)
      exact Sym2.mem_map.mpr ⟨y,(D i).line_vertices f y |>.mp (hPoint.symm ▸ hx),hy⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Sym2.mem_map.mp hx
      rw [hPS i y]
      exact (D i).line_vertices f y |>.mpr hy
  have hArc : ∀ (e : H.edgeSet) {x y : X}, e.val = s(x,y) →
      IsLineWithEnds (line e) (p x) (p y) := by
    intro e x y he
    rcases hr : rep e with f | ⟨i,f⟩
    · rw [hOrdLine hr]
      have h := P.linked_line f
      rw [← hLeft,← hRight] at h
      rcases Sym2.eq_iff.mp ((hOrdPair hr).symm.trans he) with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact hl ▸ hr ▸ h
      · exact hl ▸ hr ▸ h.symm
    · rw [hLocalLine hr]
      obtain ⟨⟨u,v⟩,huv⟩ := Sym2.mk_surjective (localEdge i f).val
      change s(u,v) = (localEdge i f).val at huv
      have h := (D i).ends (localEdge i f) huv.symm
      rw [← hPS i u,← hPS i v] at h
      have hPair : s(inc i u,inc i v) = s(x,y) :=
        (congrArg (Sym2.map (inc i)) huv).trans ((hLocalPair hr).trans he)
      rcases Sym2.eq_iff.mp hPair with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact hl ▸ hr ▸ h
      · exact hl ▸ hr ▸ h.symm
  have hVertex (e : H.edgeSet) (x : X) : p x ∈ line e ↔ x ∈ e.val := by
    rcases hr : rep e with f | ⟨i,f⟩
    · rw [hOrdLine hr,hOrdPair hr]
      exact hOrdVertices f x
    · rw [hLocalLine hr,← hLocalPair hr]
      exact hLocVertices i (localEdge i f) x
  have hRep : Function.Injective rep := by
    intro e f h
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective
      ((hLabels e).symm.trans ((congrArg P.torsoRepresentativeEnds h).trans (hLabels f)))
  have hCross : Pairwise fun e f : H.edgeSet => ((line e \ range p) ∩ (line f \ range p)).Finite := by
    intro e f hef
    rcases he : rep e with a | ⟨i,a⟩ <;> rcases hf : rep f with b | ⟨j,b⟩
    · rw [hOrdLine he,hOrdLine hf]
      apply P.drawing.drawing.finite_V.subset
      rintro z ⟨⟨hz,_⟩,⟨hz',_⟩⟩
      by_contra hn
      have hA := (P.drawing.edge a).property
      have hB := (P.drawing.edge b).property
      have hzA : z ∈ (P.drawing.edge a).val := (P.drawing.drawing.closure_diff_V hA) ▸ ⟨hz,hn⟩
      have hzB : z ∈ (P.drawing.edge b).val := (P.drawing.drawing.closure_diff_V hB) ▸ ⟨hz',hn⟩
      have hab := P.drawing.drawing.edge_eq_of_mem hA hB hzA hzB
      exact hef (hRep (he.trans ((congrArg Sum.inl (P.drawing.edge.injective (Subtype.ext hab))).trans hf.symm)))
    · rw [hOrdLine he,hLocalLine hf]
      exact ((finite_singleton (p (ordRight a))).insert (p (ordLeft a))).subset
        (fun _ hz => hOrdDisc a j ⟨hz.1.1,hLocInside j _ hz.2.1⟩)
    · rw [hLocalLine he,hOrdLine hf]
      exact ((finite_singleton (p (ordRight b))).insert (p (ordLeft b))).subset
        (fun _ hz => hOrdDisc b i ⟨hz.2.1,hLocInside i _ hz.1.1⟩)
    · by_cases hij : i = j
      · subst j
        rw [hLocalLine he,hLocalLine hf]
        have hab : localEdge i a ≠ localEdge i b := fun h => by
          have h' : a = b := Subtype.ext ((hLocal i a).symm.trans
            ((congrArg (fun g : (S.society i.val).coe.edgeSet => Sym2.map Subtype.val g.val) h).trans
              (hLocal i b)))
          exact hef (hRep (he.trans (h'.symm ▸ hf.symm)))
        have hRange : range (D i).point ⊆ range p := by
          rintro _ ⟨x,rfl⟩
          exact ⟨inc i x,hPS i x⟩
        exact ((D i).finite_crossings hab).subset
          (fun _ hz => ⟨⟨hz.1.1,fun h => hz.1.2 (hRange h)⟩,⟨hz.2.1,fun h => hz.2.2 (hRange h)⟩⟩)
      · rw [hLocalLine he,hLocalLine hf]
        apply ((Set.toFinite (S.boundary i.val ∩ S.boundary j.val)).image P.point).subset
        exact fun _ hz => P.disc_inter (fun h => hij (Subtype.ext h))
          ⟨hLocInside i _ hz.1.1,hLocInside j _ hz.2.1⟩
  let F : TWCrossingDrawing s.Space H := ⟨p,line,hArc,hVertex,hCross⟩
  refine ⟨⟨F,D,rep,hLabels,hPB,hPD,hPS,hSupport,hRim,hOpen,fun _ _ h => hOrdLine h,?_⟩⟩
  intro i e
  let f := (inc i).mapEdgeSet e
  have hMap : Sym2.map Subtype.val f.val = Sym2.map Subtype.val e.val := by
    change Sym2.map Subtype.val (Sym2.map (inc i) e.val) = _
    exact Sym2.map_map e.val
  have hMem : Sym2.map Subtype.val f.val ∈ (S.society i.val).edgeSet := by
    rw [hMap]
    change e.val ∈ Sym2.map Subtype.val ⁻¹' (S.society i.val).edgeSet
    exact (Subgraph.edgeSet_coe (G' := S.society i.val)) ▸ e.property
  let g : (S.society i.val).edgeSet := ⟨_,hMem⟩
  have hg : localEdge i g = e := Subtype.ext
    (Sym2.map.injective Subtype.val_injective ((hLocal i g).trans hMap))
  exact (hLocalLine (hPriority f i.val i.property hMem)).trans (congrArg (D i).line hg)

/-- The positioned torso uses the original literal arc at every linked
edge having an endpoint outside the domains of apex localisation. -/
theorem TorsoCrossingDrawing.preserves_exterior_arc [Finite V] [T2Space s.Space]
    (D : P.TorsoCrossingDrawing) {J : Type} {major : Set V}
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order) (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    (e : P.Edge) {x : V} (hx : x ∈ s((P.graph.left e).val,(P.graph.right e).val))
    (hOutside : ∀ j, P.point x ∉ inner j) :
    D.drawing.line (P.torsoOrdinaryEdge e) = closure (P.drawing.edge e).val :=
  D.ordinary_line _ e (P.torso_representative_eq_of_endpoint_outside hConn hMajor hMajorA τ hOrder
    inner hFit e hx hOutside _ (D.ends (P.torsoOrdinaryEdge e)))

end Placed
end Paper2.Surfaces.ApexSegregation
