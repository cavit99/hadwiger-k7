module

public import Paper2.HighTangle.CleanDiscWalks
public import Paper2.HighTangle.AnnulusDrawing
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor SimpleGraph Surface Set GM09.PlanarNests

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

/-- The ends of a link in a labelled drawing recover its unique original
simple-graph edge. -/
theorem SurfaceGraphDrawing.edge_label (D : SurfaceGraphDrawing S G)
    {a b : V} {line : Set S} (hl : D.drawing.toGraph.IsLink line (D.vertexPoint a) (D.vertexPoint b)) :
    G.Adj a b ∧ D.edgePoint s(a, b) = line := by
  classical
  let e := D.edge.symm ⟨line, hl.edge_mem⟩
  have he : (D.edge e).val = line := congrArg Subtype.val (D.edge.apply_symm_apply ⟨line, hl.edge_mem⟩)
  have ends {v : V} (hv : v ∈ e.val) : v = a ∨ v = b := by
    have hcl := (D.incident v e).2 hv
    rw [he] at hcl
    have h := (show closure line ∩ D.drawing.V = {D.vertexPoint a, D.vertexPoint b} from hl.2.2.2) ▸
      (show D.vertexPoint v ∈ closure line ∩ D.drawing.V from ⟨hcl, (D.vertex v).property⟩)
    exact h.elim (fun h => Or.inl (D.vertexPoint_injective h)) (fun h => Or.inr (D.vertexPoint_injective h))
  have pair (p : Sym2 V) (hp : p ∈ G.edgeSet) (h : ∀ v ∈ p, v = a ∨ v = b) : p = s(a, b) := by
    induction p using Sym2.inductionOn with
    | _ x y =>
      have hxy := G.mem_edgeSet.1 hp
      rcases h x (Sym2.mem_mk_left _ _) with hx | hx <;> rcases h y (Sym2.mem_mk_right _ _) with hy | hy
      · exact (hxy.ne (hx.trans hy.symm)).elim
      · rw [hx, hy]
      · exact Sym2.eq_iff.2 (Or.inr ⟨hx, hy⟩)
      · exact (hxy.ne (hx.trans hy.symm)).elim
  have hPair := pair e.val e.property (fun _ => ends)
  have hAdj := G.mem_edgeSet.1 (show s(a, b) ∈ G.edgeSet from hPair ▸ e.property)
  refine ⟨hAdj, ?_⟩
  rw [SurfaceGraphDrawing.edgePoint, dite_eq_left (G.mem_edgeSet.2 hAdj)]
  exact (congrArg (fun x : G.edgeSet => (D.edge x).val) (Subtype.ext hPair.symm)).trans he

/-- Lift a drawn walk to the original vertex and edge labels. -/
theorem SurfaceGraphDrawing.labelled_walk (D : SurfaceGraphDrawing S G) {x y : S}
    (W : GraphWalk D.drawing.toGraph x y) :
    let a := D.vertex.symm ⟨x, W.mem_vertexSet_of_mem_support W.start_mem_support⟩
    let b := D.vertex.symm ⟨y, W.mem_vertexSet_of_mem_support W.end_mem_support⟩
    ∃ P : G.Walk a b, W.support = P.support.map D.vertexPoint ∧ W.edges = P.edges.map D.edgePoint := by
  induction W with
  | @nil x hx =>
    refine ⟨.nil, ?_, rfl⟩
    have he := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨x, hx⟩)
    exact congrArg (fun z => [z]) he.symm
  | @cons x z y line h W ih =>
    let a := D.vertex.symm ⟨x, h.left_mem⟩
    let c := D.vertex.symm ⟨z, h.right_mem⟩
    have ha : D.vertexPoint a = x := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨x, h.left_mem⟩)
    have hc : D.vertexPoint c = z := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨z, h.right_mem⟩)
    obtain ⟨e, he⟩ := D.edge_label (a := a) (b := c) (by rwa [ha, hc])
    obtain ⟨P, hP, hPe⟩ := ih
    refine ⟨.cons e P, ?_, ?_⟩
    · change x :: W.support = D.vertexPoint a :: List.map D.vertexPoint P.support
      rw [ha, ← hP]
    · change line :: W.edges = D.edgePoint s(a, c) :: List.map D.edgePoint P.edges
      rw [he, ← hPe]

/-- A rerouted drawn path has a literal path on the original graph labels. -/
theorem SurfaceGraphDrawing.path_of_subdrawing [T2Space S] (D : SurfaceGraphDrawing S G)
    {A : Drawing S} (hA : A.IsSubdrawing D.drawing) {a b : V}
    (hpath : A.IsPathBetween (D.vertexPoint a) (D.vertexPoint b)) :
    ∃ P : G.Walk a b, P.IsPath ∧ A.V = D.vertexPoint '' walkVertices P := by
  obtain ⟨p, hp, hV, _⟩ := hpath
  obtain ⟨W, hW, _⟩ := hA.exists_walk_up p
  obtain ⟨Q, hQ, _⟩ := D.labelled_walk W
  let P : G.Walk a b := Q.copy (D.vertex.symm_apply_apply a) (D.vertex.symm_apply_apply b)
  have hPC : P.support = Q.support := Walk.support_copy _ _ _
  have hPS : W.support = P.support.map D.vertexPoint := by rw [hPC]; exact hQ
  refine ⟨P, ?_, ?_⟩
  · rw [Walk.isPath_def]
    rw [GraphWalk.IsSimple, ← hW, hPS] at hp
    exact hp.of_map _
  · rw [hV, ← hW, hPS]
    ext z
    exact List.mem_map

/-- A rerouted circuit in a simple-graph drawing lifts to a literal cycle.
The exact edge and vertex sets survive the change of labels. -/
theorem SurfaceGraphDrawing.cycle_of_subdrawing [T2Space S] (D : SurfaceGraphDrawing S G)
    {A : Drawing S} (hA : A.IsSubdrawing D.drawing) (hcycle : A.IsCircuit) :
    ∃ (a : V) (P : G.Walk a a), P.IsCycle ∧ A.V = D.vertexPoint '' walkVertices P ∧
      A.E = D.edgePoint '' {e | e ∈ P.edges} := by
  obtain ⟨x, p, hp, hpos, hV, hE⟩ := hcycle
  obtain ⟨W, hW, hWe⟩ := hA.exists_walk_up p
  obtain ⟨P, hP, hPe⟩ := D.labelled_walk W
  have hpositive : P ≠ .nil := by
    rintro h
    rw [GraphWalk.length, ← hWe, hPe, h, Walk.edges_nil, List.map_nil] at hpos
    exact (Nat.lt_irrefl 0) hpos
  rw [GraphWalk.IsSimpleClosed, ← hW, ← hWe, hP, hPe, ← List.map_tail] at hp
  refine ⟨_, P, (Walk.isCycle_def _).2 ⟨(Walk.isTrail_def _).2 (hp.2.of_map _), hpositive, hp.1.of_map _⟩, ?_, ?_⟩
  · rw [hV, ← hW, hP]
    ext z
    exact List.mem_map
  · rw [hE, ← hWe, hPe]
    ext e
    exact List.mem_map

/-- Run the annulus rerouting with literal terminal labels. Return both
working cycles and all rerouted paths on the same graph as the input paths. -/
theorem reroute_labelled_annulus [T2Space S] [ConnectedSpace S]
    (dkw : DKW2012_5_1) (hS : IsClosedSurface S) (F : SurfaceGraphDrawing S G)
    {Δ Δ₀ : Set S} (hΔ : IsClosedDisc Δ) (hF : F.drawing.U ⊆ Δ)
    {t s : ℕ} (ht : 0 < t) (R : Fin (t + s + 3) → Drawing S)
    (hRN : IsDiscNest F.drawing Δ (R 0) (R (Fin.last (t + s + 2))) R)
    (hRbd : ∀ j, Disjoint (R j).U (discBd Δ)) (hRcard : ∀ j, 2 ≤ (R j).V.ncard)
    (hInner : Δ₀ ⊆ GM14.discIns Δ (R 0)) (X Y : Fin t ↪ V)
    (hX : ∀ i, F.vertexPoint (X i) ∈ interior Δ₀)
    (hY : F.drawing.U ∩ discBd Δ = range (F.vertexPoint ∘ Y))
    (P : ∀ i, G.Walk (X i) (Y i)) (hP : ∀ i, (P i).IsPath)
    (apart : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) :
    ∃ (C : Fin s → Drawing S) (u : Fin s → V) (C' : ∀ j, G.Walk (u j) (u j))
      (Y' : Fin t ↪ V) (Q : Fin t → Drawing S) (Q' : ∀ i, G.Walk (X i) (Y' i)),
      (∀ j, (C j).IsSubdrawing F.drawing ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ ∧
        Δ₀ ⊆ interior (GM14.discIns Δ (C j))) ∧
      (∀ j, (C' j).IsCycle ∧ (C j).V = F.vertexPoint '' walkVertices (C' j) ∧
        (C j).E = F.edgePoint '' {e | e ∈ (C' j).edges}) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      Monotone (fun j => GM14.discIns Δ (C j)) ∧ range Y' = range Y ∧
      (∀ i, (Q i).IsSubdrawing F.drawing ∧ (Q i).IsPathBetween (F.vertexPoint (X i)) (F.vertexPoint (Y' i)) ∧
        (Q' i).IsPath ∧ (Q i).V = F.vertexPoint '' walkVertices (Q' i)) ∧
      (Pairwise fun i j => Disjoint (walkVertices (Q' i)) (walkVertices (Q' j))) ∧
      ∀ i j, IsDrawingPath (Drawing.inf F.drawing (C j) (Q i)) := by
  let embed : V ↪ S := ⟨F.vertexPoint, F.vertexPoint_injective⟩
  choose P₀ hP₀ hWalk₀ hSupp₀ using fun i => F.path_subdrawing (hP i)
  have apart₀ : Pairwise fun i j => Disjoint (P₀ i).V (P₀ j).V := by
    intro i j hij
    rw [hSupp₀, hSupp₀]
    exact (Set.disjoint_image_iff F.vertexPoint_injective).2 (apart hij)
  obtain ⟨C, Q, Y₀, hC, hCdis, hCnest, hY₀, hQ, hQdis, hInter⟩ :=
    annulus dkw hS hΔ hF ht R hRN hRbd hRcard hInner (X.trans embed) (Y.trans embed) hX hY
      P₀ (fun i => ⟨hP₀ i, hWalk₀ i⟩) apart₀
  have label (i : Fin t) : ∃ w : V, F.vertexPoint w = Y₀ i := by
    obtain ⟨j, hj⟩ := (show Y₀ i ∈ range (Y.trans embed) from hY₀ ▸ mem_range_self i)
    exact ⟨Y j, hj⟩
  choose y hy using label
  let Y' : Fin t ↪ V := ⟨y, fun i j he => Y₀.injective ((hy i).symm.trans ((congrArg F.vertexPoint he).trans (hy j)))⟩
  have hY' : range Y' = range Y := by
    apply Set.image_injective.mpr F.vertexPoint_injective
    have hEq : F.vertexPoint ∘ Y' = Y₀ := funext hy
    rw [← range_comp, ← range_comp, hEq]
    exact hY₀
  choose u C' hc' hCv hCe using fun j => F.cycle_of_subdrawing (hC j).1 (hC j).2.1
  have path (i : Fin t) : (Q i).IsPathBetween (F.vertexPoint (X i)) (F.vertexPoint (Y' i)) := by
    change (Q i).IsPathBetween (F.vertexPoint (X i)) (F.vertexPoint (y i))
    rw [hy]
    exact (hQ i).2
  choose Q' hq' hqv using fun i => F.path_of_subdrawing (hQ i).1 (path i)
  refine ⟨C, u, C', Y', Q, Q', hC, fun j => ⟨hc' j, hCv j, hCe j⟩, hCdis, hCnest, hY',
    fun i => ⟨(hQ i).1, path i, hq' i, hqv i⟩, ?_, hInter⟩
  intro i j hij
  apply (Set.disjoint_image_iff F.vertexPoint_injective).1
  rw [← hqv, ← hqv]
  exact hQdis hij

end Paper2.HighTangle
