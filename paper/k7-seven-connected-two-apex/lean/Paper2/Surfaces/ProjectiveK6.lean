module

public import Paper2.Surfaces.ProjectiveSquareMesh
public import Paper2.Surfaces.External
import GraphMinor.Surface.ArcTools
import GraphMinor.GM11.RadialCorners

/-! A two-edge subdivision of the complete graph in the smallest
refining projective mesh. -/

public section

namespace Paper2.Surfaces.ProjectiveSquareMesh

open SimpleGraph Set Topology GraphMinor Surface

noncomputable section

private def position (v : Fin 8) : Grid 2 :=
  ![(0,1),(1,0),(1,1),(1,2),(2,1),(2,2),(0,0),(0,2)] v

private def old (i : Fin 6) : Fin 8 := i.castLE (by decide)

private def start (e : Fin 15) : Fin 6 :=
  ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4] e

private def finish (e : Fin 15) : Fin 6 :=
  ![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5] e

private def midpoint (e : Fin 15) : Fin 8 :=
  if e = 0 then 6 else if e = 12 then 7 else old (finish e)

private def segment (e : Fin 15) (b : Bool) : Fin 8 × Fin 8 :=
  if b && decide (midpoint e ≠ old (finish e)) then (midpoint e, old (finish e))
  else (old (start e), midpoint e)

private def segmentLabel (e : Fin 15) (b : Bool) : Sym2 (Fin 8) :=
  s((segment e b).1,(segment e b).2)

private def onBoundary (a : Grid 2) : Prop :=
  a.1.val = 0 ∨ a.1.val = 3 ∨ a.2.val = 0 ∨ a.2.val = 3

private instance (a : Grid 2) : Decidable (onBoundary a) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def represents (a b : Grid 2) : Prop :=
  a = b ∨ onBoundary a ∧ b = opposite a

private instance (a b : Grid 2) : Decidable (represents a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance (a b : Grid 2) : Decidable (Step a b) := by
  unfold Step reverseDiagonal
  infer_instance

private theorem vertex_eq_of_represents {a b : Grid 2} (h : represents a b) :
    vertex a = vertex b := by
  apply (vertex_eq_iff a b).mpr
  refine h.imp_right (fun h => ⟨?_,h.2⟩)
  rcases h.1 with h | h | h | h
  · exact Or.inl (Or.inl (Subtype.ext (by norm_num [square,coord,KleinSquareMesh.scaled,h])))
  · exact Or.inl (Or.inr (Subtype.ext (by norm_num [square,coord,KleinSquareMesh.scaled,h])))
  · exact Or.inr (Or.inl (Subtype.ext (by norm_num [square,coord,KleinSquareMesh.scaled,h])))
  · exact Or.inr (Or.inr (Subtype.ext (by norm_num [square,coord,KleinSquareMesh.scaled,h])))

private theorem onBoundary_of_squareBoundary {a : Grid 2} (h : SquareBoundary (square a)) :
    onBoundary a := by
  have h0 (i : Fin 4) (hi : coord (j := 2) i = 0) : i.val = 0 := by
    have he := congrArg Subtype.val hi
    change (i.val : ℝ) / 3 = 0 at he
    exact_mod_cast (show (i.val : ℝ) = 0 by linarith)
  have h1 (i : Fin 4) (hi : coord (j := 2) i = 1) : i.val = 3 := by
    have he := congrArg Subtype.val hi
    change (i.val : ℝ) / 3 = 1 at he
    exact_mod_cast (show (i.val : ℝ) = 3 by linarith)
  rcases h with (h | h) | (h | h)
  · exact Or.inl (h0 _ h)
  · exact Or.inr (Or.inl (h1 _ h))
  · exact Or.inr (Or.inr (Or.inl (h0 _ h)))
  · exact Or.inr (Or.inr (Or.inr (h1 _ h)))

private theorem vertex_position_injective : Function.Injective (vertex ∘ position) := by
  intro a b he
  obtain h | ⟨hB,h⟩ := (vertex_eq_iff _ _).mp he
  · exact (show ∀ a b, position a = position b → a = b by decide) a b h
  · exact False.elim ((show ∀ a b, onBoundary (position a) →
      position b ≠ opposite (position a) by decide) a b (onBoundary_of_squareBoundary hB) h)

private theorem segment_representatives :
    ∀ e b, ∃ a c,
      represents (position (segment e b).1) a ∧
      represents (position (segment e b).2) c ∧ (Step a c ∨ Step c a) := by
  decide

private theorem segment_disjoint :
    ∀ e f, e ≠ f → ∀ b c, segmentLabel e b ≠ segmentLabel f c := by
  decide

private theorem segment_common_vertex :
    ∀ e f, e ≠ f → ∀ b c v, v ∈ segmentLabel e b → v ∈ segmentLabel f c →
      v = old (start e) ∨ v = old (finish e) := by
  decide

private theorem segment_branch_vertex :
    ∀ e b v, old v ∈ segmentLabel e b → v = start e ∨ v = finish e := by
  decide

private theorem different_ends :
    ∀ e, start e ≠ finish e := by
  decide

private theorem extra_ends :
    ∀ e, midpoint e ≠ old (finish e) →
      midpoint e ≠ old (start e) ∧ old (start e) ≠ old (finish e) := by
  decide

private def meshDrawing : SimpleDrawing .projective (graph 2) := drawing (by decide)

private def placed (i : Fin 8) : SurfaceKind.projective.Space :=
  (meshDrawing.vertex (vertex (position i))).val

private theorem placed_injective : Function.Injective placed :=
  fun _ _ h => vertex_position_injective (meshDrawing.vertex.injective (Subtype.ext h))

private theorem segment_adj (e : Fin 15) (b : Bool) :
    (graph 2).Adj (vertex (position (segment e b).1)) (vertex (position (segment e b).2)) := by
  obtain ⟨a,c,ha,hc,h | h⟩ := segment_representatives e b <;>
    rw [vertex_eq_of_represents ha,vertex_eq_of_represents hc]
  · exact graph_step (by decide) h
  · exact (graph_step (by decide) h).symm

private def meshSegment (e : Fin 15) (b : Bool) : (graph 2).edgeSet :=
  ⟨s(vertex (position (segment e b).1),vertex (position (segment e b).2)),segment_adj e b⟩

private theorem meshSegment_ne_of_ne {e f : Fin 15} {b c : Bool}
    (h : segmentLabel e b ≠ segmentLabel f c) : meshSegment e b ≠ meshSegment f c := by
  intro he
  apply h
  exact Sym2.map.injective vertex_position_injective
    (congrArg (fun a : (graph 2).edgeSet => a.val) he)

private def closedSegment (e : Fin 15) (b : Bool) : Set SurfaceKind.projective.Space :=
  closure (meshDrawing.edge (meshSegment e b)).val

private theorem placed_mem_closedSegment_iff (e : Fin 15) (b : Bool) (v : Fin 8) :
    placed v ∈ closedSegment e b ↔ v ∈ segmentLabel e b := by
  change (meshDrawing.vertex (vertex (position v))).val ∈
      closure (meshDrawing.edge (meshSegment e b)).val ↔ _
  rw [meshDrawing.incident]
  exact (Sym2.mem_iff.trans ((or_congr vertex_position_injective.eq_iff
    vertex_position_injective.eq_iff).trans Sym2.mem_iff.symm))

private theorem vertex_on_closedSegment {e : Fin 15} {b : Bool}
    {x : SurfaceKind.projective.Space} (hx : x ∈ meshDrawing.drawing.V)
    (hs : x ∈ closedSegment e b) : ∃ i ∈ segmentLabel e b, x = placed i := by
  let z := meshDrawing.vertex.symm ⟨x,hx⟩
  have hz : (meshDrawing.vertex z).val = x :=
    congrArg Subtype.val (meshDrawing.vertex.apply_symm_apply ⟨x,hx⟩)
  have hj := (meshDrawing.incident z (meshSegment e b)).mp (hz.symm ▸ hs)
  rcases Sym2.mem_iff.mp hj with he | he
  · exact ⟨(segment e b).1,Sym2.mem_mk_left _ _,hz.symm.trans (congrArg
      (fun v => (meshDrawing.vertex v).val) he)⟩
  · exact ⟨(segment e b).2,Sym2.mem_mk_right _ _,hz.symm.trans (congrArg
      (fun v => (meshDrawing.vertex v).val) he)⟩

private theorem two_closedSegments_meet {e f : Fin 15} {b c : Bool}
    (hne : segmentLabel e b ≠ segmentLabel f c)
    {x : SurfaceKind.projective.Space} (hx : x ∈ closedSegment e b)
    (hy : x ∈ closedSegment f c) :
    ∃ i, i ∈ segmentLabel e b ∧ i ∈ segmentLabel f c ∧ x = placed i := by
  have hv := GM11.closure_inter_subset_V (meshDrawing.edge (meshSegment e b)).property
    (meshDrawing.edge (meshSegment f c)).property
    (fun h => meshSegment_ne_of_ne hne (meshDrawing.edge.injective (Subtype.ext h))) ⟨hx,hy⟩
  obtain ⟨i,hi,he⟩ := vertex_on_closedSegment hv hx
  exact ⟨i,hi,(placed_mem_closedSegment_iff f c i).mp (he ▸ hy),he⟩

private theorem closedSegment_isLine (e : Fin 15) (b : Bool) :
    IsLineWithEnds (closedSegment e b) (placed (segment e b).1) (placed (segment e b).2) := by
  have hne := placed_injective.ne (vertex_position_injective.ne_iff.mp (segment_adj e b).ne)
  apply GM11.isLine_closure (meshDrawing.edge (meshSegment e b)).property hne
  ext x
  constructor
  · rintro ⟨hx,hv⟩
    obtain ⟨i,hi,rfl⟩ := vertex_on_closedSegment hv hx
    exact (Sym2.mem_iff.mp hi).imp (congrArg placed) (congrArg placed)
  · rintro (rfl | rfl)
    · exact ⟨(placed_mem_closedSegment_iff e b _).mpr (Sym2.mem_mk_left _ _),
        (meshDrawing.vertex (vertex (position (segment e b).1))).property⟩
    · exact ⟨(placed_mem_closedSegment_iff e b _).mpr (Sym2.mem_mk_right _ _),
        (meshDrawing.vertex (vertex (position (segment e b).2))).property⟩

private def closedRoute (e : Fin 15) : Set SurfaceKind.projective.Space :=
  closedSegment e false ∪ closedSegment e true

private theorem closedRoute_isLine (e : Fin 15) :
    IsLineWithEnds (closedRoute e) (placed (old (start e))) (placed (old (finish e))) := by
  classical
  by_cases h : midpoint e = old (finish e)
  · have hs : segment e true = segment e false := by simp [segment,h]
    have he : meshSegment e true = meshSegment e false :=
      Subtype.ext (congrArg (fun p : Fin 8 × Fin 8 =>
        s(vertex (position p.1),vertex (position p.2))) hs)
    have hS : closedSegment e true = closedSegment e false := by simp only [closedSegment,he]
    rw [closedRoute,hS,union_self]
    simpa only [segment,Bool.false_and,Bool.false_eq_true,ite_false,h] using closedSegment_isLine e false
  · have hL : segment e false = (old (start e),midpoint e) := by simp [segment]
    have hR : segment e true = (midpoint e,old (finish e)) := by simp [segment,h]
    have hne : segmentLabel e false ≠ segmentLabel e true := by
      rw [segmentLabel,segmentLabel,hL,hR,ne_eq,Sym2.eq_iff]
      exact fun he => he.elim (fun h' => (extra_ends e h).1 h'.1.symm)
        (fun h' => (extra_ends e h).2 h'.1)
    have hInt : closedSegment e false ∩ closedSegment e true = {placed (midpoint e)} := by
      ext x
      constructor
      · rintro ⟨h₀,h₁⟩
        obtain ⟨i,hi,hj,rfl⟩ := two_closedSegments_meet hne h₀ h₁
        simp only [segmentLabel,hL,hR,Sym2.mem_iff] at hi hj
        have he : i = midpoint e := hi.resolve_left fun h' =>
          hj.elim (fun h'' => (extra_ends e h).1 (h''.symm.trans h'))
            (fun h'' => (extra_ends e h).2 (h'.symm.trans h''))
        exact congrArg placed he
      · rintro rfl
        refine ⟨(placed_mem_closedSegment_iff e false _).mpr ?_,
          (placed_mem_closedSegment_iff e true _).mpr ?_⟩
        · rw [segmentLabel,hL]
          exact Sym2.mem_mk_right _ _
        · rw [segmentLabel,hR]
          exact Sym2.mem_mk_left _ _
    have h₀ := closedSegment_isLine e false
    have h₁ := closedSegment_isLine e true
    rw [hL] at h₀
    rw [hR] at h₁
    exact Surface.IsLineWithEnds.union h₀ h₁ hInt

private def edgeCode (e : Fin 15) : (clique 6).edgeSet :=
  ⟨s(start e,finish e),different_ends e⟩

private theorem edgeCode_bijective : Function.Bijective edgeCode := by
  constructor
  · intro e f he
    exact (show ∀ e f, s(start e,finish e) = s(start f,finish f) → e = f by decide)
      e f (congrArg (fun g : (clique 6).edgeSet => g.val) he)
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨e,he⟩ := (show ∀ a b : Fin 6, a ≠ b → ∃ e,
      s(start e,finish e) = s(a,b) by decide) a b h
    exact ⟨e,Subtype.ext he⟩

/-- The projective plane supports the complete graph of order six.
The mesh paths through the corner and the antipodal side are
suppressed, preserving all six labelled vertices. -/
theorem projective_has_clique_six_embedding : HasSurfaceEmbedding .projective (clique 6) := by
  choose γ hγ hRange h₀ h₁ using fun e => (closedRoute_isLine e).exists_arc
  have from_segment {e : Fin 15} {x : SurfaceKind.projective.Space} (hx : x ∈ closedRoute e) :
      ∃ b, x ∈ closedSegment e b := hx.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have inner_excludes_ends (e : Fin 15) (t : unitInterval) (ht : t ∈ arcInterior) :
      γ e t ≠ placed (old (start e)) ∧ γ e t ≠ placed (old (finish e)) := by
    constructor
    · intro h
      have ht' : t = 0 := (hγ e).2 (h.trans (h₀ e).symm)
      subst t
      exact (lt_irrefl (0 : ℝ)) ht.1
    · intro h
      have ht' : t = 1 := (hγ e).2 (h.trans (h₁ e).symm)
      subst t
      exact (lt_irrefl (1 : ℝ)) ht.2
  let A : ArcLayout .projective (fun (v : Fin 6) (e : Fin 15) => v ∈ s(start e,finish e)) := {
    point := ⟨placed ∘ old,placed_injective.comp (fun _ _ he =>
      Fin.ext (congrArg (fun v : Fin 8 => v.val) he))⟩
    first := start
    last := finish
    incident := fun _ _ => Sym2.mem_iff
    arc := γ
    continuous := fun e => (hγ e).1
    injective := fun e => (hγ e).2
    at_first := h₀
    at_last := h₁
    avoids_vertices := by
      intro e
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,he⟩ ⟨v,rfl⟩
      obtain ⟨b,hb⟩ := from_segment (he ▸ (hRange e ▸ mem_range_self t))
      rcases segment_branch_vertex e b v ((placed_mem_closedSegment_iff e b _).mp hb) with rfl | rfl
      · exact (inner_excludes_ends e t ht).1 he
      · exact (inner_excludes_ends e t ht).2 he
    disjoint := by
      intro e f hne
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨t,ht,he⟩ ⟨u,_,hf⟩
      obtain ⟨b,hb⟩ := from_segment (he ▸ (hRange e ▸ mem_range_self t))
      obtain ⟨c,hc⟩ := from_segment (hf ▸ (hRange f ▸ mem_range_self u))
      obtain ⟨i,hi,hj,hx⟩ := two_closedSegments_meet (segment_disjoint e f hne b c) hb hc
      rcases segment_common_vertex e f hne b c i hi hj with rfl | rfl
      · exact (inner_excludes_ends e t ht).1 (he.trans hx)
      · exact (inner_excludes_ends e t ht).2 (he.trans hx) }
  let D := A.toLabelledDrawing
  let e := Equiv.ofBijective edgeCode edgeCode_bijective
  refine ⟨{ drawing := D.drawing, vertex := D.vertex, edge := e.symm.trans D.edge
            incident := ?_ }⟩
  intro v f
  have hF := D.incident v (e.symm f)
  change _ ↔ v ∈ (edgeCode (e.symm f)).val at hF
  rw [show edgeCode (e.symm f) = f from e.apply_symm_apply f] at hF
  exact hF

end

end Paper2.Surfaces.ProjectiveSquareMesh
