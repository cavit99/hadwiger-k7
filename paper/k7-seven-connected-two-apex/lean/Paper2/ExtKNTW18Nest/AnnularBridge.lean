module

public import Paper2.ExtKNTW18Nest.AnnularShell
import Paper2.ExtKNTW18Nest.BandSchedule
import Paper2.ExtKNTW18Nest.TightNest

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E X F : Type}

private theorem walk_cast_start {B : Graph V E} {u v w : V}
    (h : u = v) (W : GraphWalk B v w) :
    ∃ W' : GraphWalk B u w, W'.support = W.support := by
  cases h
  exact ⟨W, rfl⟩

private theorem walk_projects {H : Graph X F} {B : Graph V E} (f : X → V)
    (hV : ∀ x ∈ V(H), f x ∈ V(B))
    (hE : ∀ e x y, H.IsLink e x y → f x = f y ∨ ∃ e', B.IsLink e' (f x) (f y))
    {x y : X} (W : GraphWalk H x y) :
    ∃ W' : GraphWalk B (f x) (f y), ∀ v ∈ W'.support, v ∈ W.support.map f := by
  induction W with
  | nil hx =>
    exact ⟨.nil (hV _ hx), fun _ hv => hv⟩
  | cons he _ IH =>
    obtain ⟨W', hW'⟩ := IH
    rcases hE _ _ _ he with heq | ⟨e, he'⟩
    · obtain ⟨U, hU⟩ := walk_cast_start heq W'
      refine ⟨U, fun v hv => ?_⟩
      simp only [GraphWalk.support, List.map_cons]
      exact List.mem_cons_of_mem _ (hW' v (hU ▸ hv))
    · refine ⟨.cons he' W', fun v hv => ?_⟩
      simp only [GraphWalk.support, List.map_cons, List.mem_cons] at hv ⊢
      exact hv.imp_right (hW' v)

/-- If an opened shell bridge has two outer feet, its internal path
projects to a chord of the original ring. The projected path can be
simplified even when the projection identifies slit endpoints. -/
theorem opened_shell_bridge_has_one_ring_foot
    {H J : Graph X F} {B : Graph V E} {A C : Set V} {T : Set X}
    (f : X → V) (hV : ∀ x ∈ V(H), f x ∈ V(B))
    (hE : ∀ e x y, H.IsLink e x y → f x = f y ∨ ∃ e', B.IsLink e' (f x) (f y))
    (hfront : ∀ x ∈ V(H), f x ∈ A ∪ C → x ∈ V(J))
    (hT : T ⊆ V(J)) (hfT : MapsTo f T C) (hf : InjOn f T)
    (hconv : ∀ {Q : Graph V E} {a b : V}, IsGraphPathWithEnds B Q a b → a ≠ b →
      a ∈ C → b ∈ C → V(Q) ⊆ (V(B) \ (A ∪ C)) ∪ {a, b} → False)
    (K : Graph X F) (hK : GM14.IsBridge H J K) :
    (V(K) ∩ T).Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨P, hP, hPV⟩ := path_in_bridge hK ⟨hx.1, hT hx.2⟩ ⟨hy.1, hT hy.2⟩ hne
  obtain ⟨hPH, W, _, hW, _⟩ := hP.mono hK.2.1
  obtain ⟨W', hW'⟩ := walk_projects f (fun v hv => hV v (hPH.vertexSet_mono hv))
    (fun e u v he => hE e u v (he.mono hPH)) W
  obtain ⟨Q, hQ, hQV, _⟩ := exists_isGraphPathWithEnds_of_walk W'
  apply hconv hQ (fun h => hne (hf hx.2 hy.2 h)) (hfT hx.2) (hfT hy.2)
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hW' _ (hQV hv))
  have haP : a ∈ V(P) := hW.symm ▸ (show a ∈ {v | v ∈ W.support} from ha)
  rcases hPV haP with ha' | (rfl | rfl)
  · have haH := hK.2.1.vertexSet_mono ha'.1
    exact Or.inl ⟨hV _ haH, fun h => ha'.2 (hfront _ haH h)⟩
  · exact Or.inr (mem_insert _ _)
  · exact Or.inr (mem_insert_of_mem _ rfl)

variable {G : Graph V E}

/-- A path in the stripped annular shell with two ring ends and no
intermediate bank vertices satisfies the geometric chord exclusion. -/
theorem no_chord_in_stripped_annular_shell (Γ : GraphDrawing G EuclideanPlane)
    {D R : Set EuclideanPlane} (hD : IsClosedDisc D)
    {B C : Graph V E} (hB : B ≤ G)
    (hband : graphDrawingSubgraphU Γ B ⊆ R \ interior D)
    (hBE : Disjoint E(B) E(C))
    (hopen : ∀ e ∈ E(B), Disjoint (graphDrawingEdgeSet Γ e) (frontier D ∪ frontier R))
    {A : Set V} (hA : ∀ v ∈ V(B), vertexPt Γ v ∈ frontier D → v ∈ A)
    (hconv : ∀ {Q : Graph V E} {a b : V}, IsGraphPathWithEnds G Q a b → a ≠ b →
      V(Q) ∩ V(C) = {a, b} → Disjoint E(Q) E(C) →
      graphDrawingSubgraphU Γ Q ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ Q \ {vertexPt Γ a, vertexPt Γ b}) → False)
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds B Q a b) (hne : a ≠ b)
    (ha : a ∈ V(C)) (hb : b ∈ V(C))
    (hQV : V(Q) ⊆ (V(B) \ (A ∪ V(C))) ∪ {a, b}) : False := by
  have hQN := hQ.le.trans hB
  have hQR := (graphDrawingSubgraphU_mono Γ hQ.le).trans hband
  refine hconv (hQ.mono hB) hne ?_ (hBE.mono_left hQ.le.edgeSet_mono) (hQR.trans sdiff_subset) ?_
  · refine subset_antisymm (fun v hv => (hQV hv.1).resolve_left fun h => h.2 (Or.inr hv.2)) ?_
    rintro _ (rfl | rfl)
    · exact ⟨hQ.left_mem, ha⟩
    · exact ⟨hQ.right_mem, hb⟩
  · refine Set.disjoint_left.mpr fun z hz hzQ => ?_
    have hzfront : z ∈ frontier D :=
      hD.isCompact.isClosed.frontier_eq.symm ▸ ⟨hz, (hQR hzQ.1).2⟩
    rcases mem_subgraphU_cases Γ hQN hzQ.1 with ⟨v, hv, rfl⟩ | ⟨e, he, hze, _⟩
    · rcases hQV hv with hv' | (rfl | rfl)
      · exact hv'.2 (Or.inl (hA v hv'.1 hzfront))
      · exact hzQ.2 (mem_insert _ _)
      · exact hzQ.2 (mem_insert_of_mem _ rfl)
    · exact Set.disjoint_left.mp (hopen e (hQ.le.edgeSet_mono he)) hze (Or.inl hzfront)

end Paper2.ExtKNTW18Nest
