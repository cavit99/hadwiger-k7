module

public import Paper2.ExtHT2018.TripodRerouting

/-! Paths in the three arms on the outer side of a tripod. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision.Tripod

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
  {M : Subdivision F G} (P : Tripod M)

theorem outer_subset_core : P.outer ⊆ P.core := by
  intro z hz
  exact hz.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr

theorem outer_meets_image {z : V} (hz : z ∈ P.outer) (h : z ∈ (M.image ⊤).verts) :
    z ∈ P.cut := by
  rcases hz with hs | hl
  · exact (P.side_meets z hs h).imp id Or.inl
  · have he := P.link_meets z hl h
    exact Or.inr (Or.inr (P.link_centre z hl
      (he.symm ▸ (P.centre.append P.tail).end_mem_support)))

theorem outer_meets_centre {z : V} (hz : z ∈ P.outer)
    (h : z ∈ (P.centre.append P.tail).support) : z = P.y₃ :=
  hz.elim (fun hs => (List.disjoint_left.mp P.side_centre_disjoint hs h).elim)
    (fun hl => P.link_centre z hl h)

theorem first_hit {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {T : Set V} (hb : b ∈ T) :
    ∃ t ∈ T, ∃ q : G.Walk a t, q.IsPath ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧ ∀ z ∈ q.support, z ∈ T → z = t := by
  classical
  let feasible (n : ℕ) := ∃ t ∈ T, ∃ q : G.Walk a t,
    q.IsPath ∧ (∀ z ∈ q.support, z ∈ p.support) ∧ q.length = n
  have hex : ∃ n, feasible n := ⟨p.length,b,hb,p,hp,fun _ h => h,rfl⟩
  obtain ⟨t,ht,q,hq,hsub,hlen⟩ := Nat.find_spec hex
  refine ⟨t,ht,q,hq,hsub,fun z hz hzT => ?_⟩
  by_contra hne
  have h := Nat.find_min' hex (show feasible (q.takeUntil z hz).length from
    ⟨z,hzT,q.takeUntil z hz,hq.takeUntil hz,
      fun w hw => hsub w (q.support_takeUntil_subset_support hz hw),rfl⟩)
  exact (not_lt_of_ge (hlen.trans_le h)) (q.length_takeUntil_lt_length hz hne)

private theorem side_middle_not_on_image : P.x₃ ∉ (M.image ⊤).verts := by
  intro h
  have he := P.link_meets _ P.link.start_mem_support h
  exact List.disjoint_left.mp P.side_centre_disjoint
    ((Walk.mem_support_append_iff _ _).mpr (Or.inl P.sideLeft.end_mem_support))
    (he.symm ▸ (P.centre.append P.tail).end_mem_support)

private theorem sideRight_avoids_left : P.x₁ ∉ P.sideRight.support := by
  intro h
  have hne : P.x₁ ≠ P.x₃ := fun he => P.side_middle_not_on_image
    (he ▸ Or.inr ⟨P.a,P.b,P.edge,P.middle_mem_segment (Or.inl P.middleLeft.start_mem_support)⟩)
  exact P.side_path.ne_of_mem_support_of_append hne P.sideLeft.start_mem_support h rfl

theorem linkRight_path : (P.link.reverse.append P.sideRight).IsPath := by
  apply append_isPath_of_intersection _ _ P.link_path.reverse P.side_path.of_append_right
  intro z hz hz'
  rw [Walk.support_reverse,List.mem_reverse] at hz
  exact P.link_side z hz ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz'))

theorem linkRight_meets_image {z : V}
    (hz : z ∈ (P.link.reverse.append P.sideRight).support)
    (h : z ∈ (M.image ⊤).verts) : z = P.y₁ ∨ z = P.y₂ := by
  rcases (Walk.mem_support_append_iff _ _).mp hz with hl | hs
  · rw [Walk.support_reverse,List.mem_reverse] at hl
    exact Or.inr (P.link_meets z hl h)
  · have he := P.side_meets z ((Walk.mem_support_append_iff _ _).mpr (Or.inr hs)) h
    exact Or.inl (he.resolve_left (fun he' => P.sideRight_avoids_left (he' ▸ hs)))

/-- From an interior point in the outer arms, follow the arms to the
right endpoint while avoiding the other two ends. The resulting path
shares an interior vertex with the route from the end of the link. -/
theorem exists_route_to_right {x : V} (hx : x ∈ P.outer) (hcut : x ∉ P.cut) :
    ∃ t : G.Walk x P.y₁, t.IsPath ∧
      (∀ z ∈ t.support, z ∈ P.outer ∧ z ≠ P.x₁ ∧ z ≠ P.y₃) ∧
      ∃ w ∈ t.support, w ∈ (P.link.reverse.append P.sideRight).support ∧
        w ∉ (M.image ⊤).verts := by
  classical
  have hx₁ : x ≠ P.x₁ := fun h => hcut (Or.inl h)
  have hxy₃ : x ≠ P.y₃ := fun h => hcut (Or.inr (Or.inr h))
  have hxOld : x ∉ (M.image ⊤).verts := fun h => hcut (P.outer_meets_image hx h)
  have no_y₃ {z : V} (h : z ∈ (P.sideLeft.append P.sideRight).support) : z ≠ P.y₃ := by
    intro he
    exact List.disjoint_left.mp P.side_centre_disjoint h
      (he.symm ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl P.centre.end_mem_support))
  have rightSpec {z : V} (hz : z ∈ P.sideRight.support) :
      z ∈ P.outer ∧ z ≠ P.x₁ ∧ z ≠ P.y₃ := by
    have hs := (Walk.mem_support_append_iff P.sideLeft P.sideRight).mpr (Or.inr hz)
    exact ⟨Or.inl hs,fun h => P.sideRight_avoids_left (h ▸ hz),no_y₃ hs⟩
  rcases hx with hs | hl
  · rcases (Walk.mem_support_append_iff _ _).mp hs with hLeft | hRight
    · let t := (P.sideLeft.dropUntil x hLeft).append P.sideRight
      have ht : t.IsPath := by
        have hp := P.side_path
        rw [← P.sideLeft.take_spec hLeft,← Walk.append_assoc] at hp
        exact hp.of_append_right
      have hAvoid : P.x₁ ∉ (P.sideLeft.dropUntil x hLeft).support := by
        intro hw
        have hp := P.side_path.of_append_left
        rw [← P.sideLeft.take_spec hLeft] at hp
        exact hp.ne_of_mem_support_of_append hx₁.symm
          (P.sideLeft.takeUntil x hLeft).start_mem_support hw rfl
      refine ⟨t,ht,?_,P.x₃,
        (Walk.mem_support_append_iff _ _).mpr (Or.inr P.sideRight.start_mem_support),
        (Walk.mem_support_append_iff _ _).mpr (Or.inr P.sideRight.start_mem_support),
        P.side_middle_not_on_image⟩
      intro z hz
      rcases (Walk.mem_support_append_iff _ _).mp hz with hd | hr
      · have hw := (Walk.mem_support_append_iff P.sideLeft P.sideRight).mpr
          (Or.inl (P.sideLeft.support_dropUntil_subset_support hLeft hd))
        exact ⟨Or.inl hw,fun he => hAvoid (he ▸ hd),no_y₃ hw⟩
      · exact rightSpec hr
    · refine ⟨P.sideRight.dropUntil x hRight,P.side_path.of_append_right.dropUntil hRight,
        fun z hz => rightSpec (P.sideRight.support_dropUntil_subset_support hRight hz),
        x,(P.sideRight.dropUntil x hRight).start_mem_support,
        (Walk.mem_support_append_iff _ _).mpr (Or.inr hRight),hxOld⟩
  · let pre := P.link.takeUntil x hl
    let t := pre.reverse.append P.sideRight
    have hsub {z : V} (hz : z ∈ pre.reverse.support) : z ∈ P.link.support := by
      rw [Walk.support_reverse,List.mem_reverse] at hz
      exact P.link.support_takeUntil_subset_support hl hz
    have ht : t.IsPath := append_isPath_of_intersection _ _
      (P.link_path.takeUntil hl).reverse P.side_path.of_append_right
      (fun z hz hz' => P.link_side z (hsub hz)
        ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz')))
    have hNo : P.y₃ ∉ pre.support := Walk.endpoint_notMem_support_takeUntil P.link_path hl hxy₃.symm
    refine ⟨t,ht,?_,x,t.start_mem_support,(Walk.mem_support_append_iff _ _).mpr
      (Or.inl (by rw [Walk.support_reverse,List.mem_reverse]; exact hl)),hxOld⟩
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · refine ⟨Or.inr (hsub hz),?_,fun he => hNo ?_⟩
      · intro he
        have h : z ∈ (P.sideLeft.append P.sideRight).support := he.symm ▸
          (P.sideLeft.append P.sideRight).start_mem_support
        have he' := P.link_side z (hsub hz) h
        exact P.side_middle_not_on_image (he' ▸ he.symm ▸
          Or.inr ⟨P.a,P.b,P.edge,P.middle_mem_segment (Or.inl P.middleLeft.start_mem_support)⟩)
      · rw [Walk.support_reverse,List.mem_reverse] at hz
        exact he ▸ hz
    · exact rightSpec hz

end Paper2.Surfaces.HegdeThomas.Subdivision.Tripod
