module

public import Paper2.Surfaces.TWLiteralNest
public import GraphMinor.GM11.Defs
import GraphMinor.GM11.Walks

/-! Read a zone's drawing circuit with the original labels of its collar. -/

public section

namespace Paper2.Surfaces.TWVortexCollar

open GraphMinor Surface Set Function SimpleGraph GM11

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

private theorem exists_labelled_walk {D : Drawing S} {u v : S} (W : GraphWalk D.toGraph u v)
    (vertex : S → V) (edge : Set S → Sym2 V)
    (hLink : ∀ ⦃e x y⦄, D.toGraph.IsLink e x y →
      G.Adj (vertex x) (vertex y) ∧ edge e = s(vertex x,vertex y)) :
    ∃ w : G.Walk (vertex u) (vertex v),
      w.support = W.support.map vertex ∧ w.edges = W.edges.map edge := by
  induction W with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | cons h W ih =>
    obtain ⟨w,hs,he⟩ := ih
    exact ⟨.cons (hLink h).1 w,by simp [hs],by simp [he,(hLink h).2]⟩

/-- A circuit using the literal edges of a collar supplies the
corresponding closed walk on host labels and its exact boundary disc. -/
theorem exists_literalCycle_of_drawing_circuit (B : TWVortexCollar S V G)
    (D : Drawing S) (hCircuit : D.IsCircuit) {Γ : Set S} (hΓ : IsClosedDisc Γ)
    (hIn : Γ ⊆ B.disk) (hAround : B.vortex ⊆ Γ) (hRim : discBd Γ = D.U)
    (vertex : D.V → V) (edge : D.E → B.Edge)
    (hVertex : ∀ x, B.point (vertex x) = x.val)
    (hEdge : ∀ e, B.line (edge e) = closure e.val)
    (hEnds : ∀ e : D.E, closure e.val ∩ D.V =
      {B.point (B.first (edge e)),B.point (B.last (edge e))}) :
    ∃ C : B.LiteralCycle, C.disk = Γ ∧ B.point '' twWalkVertices C.walk = D.V := by
  classical
  obtain ⟨u,W,hSimple,hLength,hV,hE⟩ := hCircuit
  have hu : u ∈ D.V := W.mem_vertexSet_of_mem_support W.start_mem_support
  let lab (x : S) : V := if hx : x ∈ D.V then vertex ⟨x,hx⟩ else vertex ⟨u,hu⟩
  let ed (e : Set S) : Sym2 V :=
    if he : e ∈ D.E then (edge ⟨e,he⟩).val.val else s(lab u,lab u)
  have hLab {x : S} (hx : x ∈ D.V) : B.point (lab x) = x := by
    rw [show lab x = vertex ⟨x,hx⟩ from dite_eq_left hx]
    exact hVertex ⟨x,hx⟩
  have hEd {e : Set S} (he : e ∈ D.E) : ed e = (edge ⟨e,he⟩).val.val := dite_eq_left he
  have hLink {e x y} (h : D.toGraph.IsLink e x y) :
      G.Adj (lab x) (lab y) ∧ ed e = s(lab x,lab y) := by
    let f : D.E := ⟨e,h.1⟩
    have hPair : ({x,y} : Set S) = {B.point (B.first (edge f)),B.point (B.last (edge f))} :=
      h.2.2.2.symm.trans (hEnds f)
    have hLabel : ed e = s(lab x,lab y) := by
      rw [hEd h.1,B.label]
      rcases Set.pair_eq_pair_iff.mp hPair with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨B.point.injective (ha.symm.trans (hLab h.2.1).symm),
          B.point.injective (hb.symm.trans (hLab h.2.2.1).symm)⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨B.point.injective (hb.symm.trans (hLab h.2.2.1).symm),
          B.point.injective (ha.symm.trans (hLab h.2.1).symm)⟩)
    refine ⟨G.mem_edgeSet.mp (hLabel ▸ ?_),hLabel⟩
    exact (hEd h.1).symm ▸ (edge f).val.property
  obtain ⟨w,hs,he⟩ := exists_labelled_walk (G := G) W lab ed
    (fun ⦃e x y⦄ h => hLink (e := e) (x := x) (y := y) h)
  have hEdInj : InjOn ed D.E := by
    intro e he' f hf hEq
    have hEdgeEq : edge ⟨e,he'⟩ = edge ⟨f,hf⟩ :=
      Subtype.ext (Subtype.ext ((hEd he').symm.trans (hEq.trans (hEd hf))))
    have hClosure : closure e = closure f :=
      (hEdge ⟨e,he'⟩).symm.trans ((congrArg B.line hEdgeEq).trans (hEdge ⟨f,hf⟩))
    rw [← D.closure_diff_V he',← D.closure_diff_V hf,hClosure]
  have hPos : 0 < w.length := by rw [← Walk.length_edges,he,List.length_map]; exact hLength
  have hCycle : w.IsCycle := by
    refine ⟨⟨⟨?_⟩,fun hn => (Nat.ne_of_gt hPos) (hn ▸ rfl)⟩,?_⟩
    · rw [he]
      exact hSimple.2.map_on fun e he' f hf hEq =>
        hEdInj (hE.symm ▸ he') (hE.symm ▸ hf) hEq
    · rw [hs,← List.map_tail]
      exact hSimple.1.map_on fun x hx y hy hxy =>
        (hLab (W.mem_vertexSet_of_mem_support (List.mem_of_mem_tail hx))).symm.trans
          ((congrArg B.point hxy).trans (hLab (W.mem_vertexSet_of_mem_support (List.mem_of_mem_tail hy))))
  have hLift {e : Sym2 V} (he' : e ∈ w.edges) :
      ∃ f : D.E, e = (edge f).val.val := by
    rw [he] at he'
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he'
    exact ⟨⟨f,hE.symm ▸ hf⟩,hEd (hE.symm ▸ hf)⟩
  have hLower (f : D.E) : (edge f).val.val ∈ w.edges := by
    rw [he,← hEd f.property]
    refine List.mem_map.mpr ⟨f.val,?_,rfl⟩
    exact Eq.mp (congrArg (fun edges : Set (Set S) => f.val ∈ edges) hE) f.property
  have hVertices : B.point '' twWalkVertices w = D.V := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      change v ∈ w.support at hv
      rw [hs] at hv
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
      have hx := W.mem_vertexSet_of_mem_support hp
      exact (hLab hx).symm ▸ hx
    · intro hx
      refine ⟨lab x,?_,hLab hx⟩
      change lab x ∈ w.support
      rw [hs]
      refine List.mem_map.mpr ⟨x,?_,rfl⟩
      rwa [hV] at hx
  have hBoundary : discBd Γ = ⋃ e : B.Edge, ⋃ (_ : e.val.val ∈ w.edges), B.line e := by
    ext p
    rw [hRim]
    simp only [mem_iUnion]
    constructor
    · intro hp
      rw [D.U_eq] at hp
      rcases hp with hpV | hpE
      · obtain ⟨v,hv,rfl⟩ := hVertices.symm ▸ hpV
        obtain ⟨e,he',hv'⟩ := (w.mem_support_iff_exists_mem_edges_of_not_nil hCycle.not_nil).mp hv
        obtain ⟨f,hf⟩ := hLift he'
        refine ⟨edge f,hLower f,?_⟩
        rw [hf,B.label,Sym2.mem_iff] at hv'
        exact hv'.elim (fun h => h.symm ▸ (B.arc (edge f)).left_mem)
          (fun h => h.symm ▸ (B.arc (edge f)).right_mem)
      · obtain ⟨e,he',hp'⟩ := mem_iUnion₂.mp hpE
        exact ⟨edge ⟨e,he'⟩,hLower ⟨e,he'⟩,(hEdge ⟨e,he'⟩).symm ▸ hp'⟩
    · rintro ⟨e,he',hp⟩
      obtain ⟨f,hf⟩ := hLift he'
      have hEq : e = edge f := Subtype.ext (Subtype.ext hf)
      exact D.closure_subset_U f.property (hEdge f ▸ hEq ▸ hp)
  exact ⟨⟨lab u,w,hCycle,fun e he' => by
    obtain ⟨f,hf⟩ := hLift he'
    exact hf.symm ▸ (edge f).property,Γ,hΓ,hIn,hAround,hBoundary⟩,rfl,hVertices⟩

end Paper2.Surfaces.TWVortexCollar
