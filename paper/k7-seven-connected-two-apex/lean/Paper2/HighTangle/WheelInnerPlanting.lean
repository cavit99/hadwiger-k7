module

public import Paper2.HighTangle.WheelAnnularRails
public import Paper2.HighTangle.WheelSubdivisionTransfer

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface

attribute [local instance] wheelCopyOrder

variable {p : ℕ} {U : Type} {Q : SimpleGraph U}

def wheelCentreHom (i : Fin p) : wheelForkTemplate →g wheelCopies p :=
  ⟨fun u => (i, wheelCentreInclusion u), fun h => Or.inl ⟨rfl, wheelGadget_includes_wheel h⟩⟩

theorem wheelCentreHom_injective (i : Fin p) : Function.Injective (wheelCentreHom i) :=
  fun _ _ he => wheelCentreInclusion.injective (congrArg Prod.snd he)

variable (S : TemplateSubdivision (wheelCopies p) Q) (D : SurfaceGraphDrawing SphereSpace Q)
  (i : Fin p) (E : WheelEnclosure S D i 0)

private theorem wheel_centre_side {u : Fin 40} (hu : wheelLayer (wheelCentreInclusion u) = 0) :
    D.vertexPoint (S.vertex (wheelCentreHom i u)) ∈ interior E.disc := by
  let W : (wheelCopies p).Walk (wheelCentreHom i u) (wheelCentreHom i u) := .nil
  have hW : walkVertices W ⊆ wheelInside i (wheelMiddle 0) := by
    intro w hw
    have hw' : w = wheelCentreHom i u := List.mem_singleton.1 hw
    subst w
    exact ⟨rfl, by change wheelLayer (wheelCentreInclusion u) < 1; rw [hu]; decide⟩
  exact E.inside W hW (S.drawnWalk_mem_of_mem_support D W W.start_mem_support)

/-- A wheel edge ending at an inner-ring vertex meets that ring only at its
original foot. All earlier vertices lie in the strict inner disc. -/
private theorem wheel_centre_edge_foot {u : Fin 40} {k : Fin 4}
    (hu : wheelLayer (wheelCentreInclusion u) = 0) (h : wheelForkTemplate.Adj u (wheelForkFoot k)) :
    ∀ x ∈ (S.replacement ((wheelCentreHom i).map_adj h)).support,
      x ≠ S.vertex (wheelCentreHom i (wheelForkFoot k)) → D.vertexPoint x ∈ interior E.disc := by
  let e := (wheelCentreHom i).map_adj h
  let C := wheelCopyRing i 0
  have hMeet : walkVertices e.toWalk ∩ walkVertices C ⊆ {wheelCentreHom i (wheelForkFoot k)} := by
    intro w hw
    have he := hw.1
    change w ∈ e.toWalk.support at he
    rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at he
    rcases he with rfl | he
    · have hw' := hw.2
      change wheelCentreHom i u ∈ walkVertices (wheelCopyRing i 0) at hw'
      rw [wheelCopyRing_vertices] at hw'
      have hh : wheelLayer (wheelCentreInclusion u) = 1 := hw'.2
      omega
    · exact he
  have hMeet' : walkVertices (S.replacement e) ∩ walkVertices (S.liftWalk C) ⊆
      {S.vertex (wheelCentreHom i (wheelForkFoot k))} := by
    have hh : S.liftWalk e.toWalk = S.replacement e := by
      simp only [TemplateSubdivision.liftWalk, Walk.append_nil]
    rw [← hh, S.inter_liftWalks _ _ (walk_edges_disjoint_of_one_vertex _ _ hMeet)]
    rintro _ ⟨w, hw, rfl⟩
    exact congrArg S.vertex (hMeet hw)
  exact fun x hx hne => (D.walk_same_side_before_last _ (S.replacement_isPath e) _
    E.isClosedDisc.isClosed E.frontier_eq hMeet' x hx hne).1 (wheel_centre_side S D i E hu)

/-- The full subdivided wheel and fork occupy the strict inner disc except
at the four original feet, including all internal subdivision vertices. -/
theorem wheel_centre_support :
    (S.restrict (wheelCentreHom i) (wheelCentreHom_injective i)).support ⊆
      {u | D.vertexPoint u ∈ interior E.disc} ∪ range (S.vertex ∘ wheelCentreHom i ∘ wheelForkFoot) := by
  intro x hx
  rcases hx with ⟨u, rfl⟩ | hx
  · rcases wheelCentre_layer_or_foot u with hu | ⟨k, rfl⟩
    · exact Or.inl (wheel_centre_side S D i E hu)
    · exact Or.inr ⟨k, rfl⟩
  · obtain ⟨e, hx⟩ := mem_iUnion.1 hx
    let a := e.val.1
    let b := e.val.2
    let edge := (wheelCentreHom i).map_adj e.2.2
    change x ∈ (S.replacement edge).support at hx
    rcases wheelCentre_layer_or_foot a with ha | ⟨k, hk⟩
    · rcases wheelCentre_layer_or_foot b with hb | ⟨k, hk⟩
      · let P := edge.toWalk
        have hP : walkVertices P ⊆ wheelInside i (wheelMiddle 0) := by
          intro v hv
          change v ∈ edge.toWalk.support at hv
          rw [Adj.support_toWalk, List.mem_cons, List.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ⟨rfl, by change wheelLayer (wheelCentreInclusion a) < 1; rw [ha]; decide⟩
          · exact ⟨rfl, by change wheelLayer (wheelCentreInclusion b) < 1; rw [hb]; decide⟩
        have hLift : S.liftWalk P = S.replacement edge := by
          simp only [P, TemplateSubdivision.liftWalk, Walk.append_nil]
        exact Or.inl (E.inside P hP (D.vertex_mem_walkTrace _ (hLift.symm ▸ hx)))
      · by_cases h : x = S.vertex (wheelCentreHom i (wheelForkFoot k))
        · exact Or.inr ⟨k, h.symm⟩
        · have e' : wheelForkTemplate.Adj a (wheelForkFoot k) := hk ▸ e.2.2
          have hx' : x ∈ (S.replacement ((wheelCentreHom i).map_adj e')).support := by
            have H : ∀ b' (h : wheelForkTemplate.Adj a b'), b = b' →
                x ∈ (S.replacement ((wheelCentreHom i).map_adj h)).support := by
              rintro _ h rfl
              exact hx
            exact H _ e' hk
          exact Or.inl (wheel_centre_edge_foot S D i E ha e' x hx' h)
    · rcases wheelCentre_layer_or_foot b with hb | ⟨l, hl⟩
      · by_cases h : x = S.vertex (wheelCentreHom i (wheelForkFoot k))
        · exact Or.inr ⟨k, h.symm⟩
        · have e' : wheelForkTemplate.Adj b (wheelForkFoot k) := hk ▸ e.2.2.symm
          have hx' : x ∈ (S.replacement ((wheelCentreHom i).map_adj e')).support := by
            have H : ∀ a' (h : wheelForkTemplate.Adj b a'), a = a' →
                x ∈ (S.replacement ((wheelCentreHom i).map_adj h)).support := by
              rintro _ h rfl
              apply (S.mem_replacement _).2
              exact (templateEdgeIndex_symm edge ▸ (S.mem_replacement edge).1 hx)
            exact H _ e' hk
          exact Or.inl (wheel_centre_edge_foot S D i E hb e' x hx' h)
      · exact (wheelForkFeet_nonadjacent k l (hk ▸ hl ▸ e.2.2)).elim

end Paper2.HighTangle
