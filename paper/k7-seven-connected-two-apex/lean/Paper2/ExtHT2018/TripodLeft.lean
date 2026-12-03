module

public import Paper2.ExtHT2018.TripodOuter

/-! An outer escape to the first leg allows its first foot to be moved. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision.Tripod

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
  {M : Subdivision F G} (P : Tripod M)

/-- If an escape reaches the first leg, its reverse followed by the
old outer arms is a new first side. Keep the segment and move the
first foot to where the escape meets it. -/
theorem exists_shorter_of_escape_to_left {x y : V} (hx : x ∈ P.outer)
    (hy : y ∈ P.far) (hyL : y ∈ P.left.support) (r : G.Walk x y) (hr : r.IsPath)
    (hrCut : ∀ z ∈ r.support, z ∉ P.cut)
    (hrCore : ∀ z ∈ r.support, z ∈ P.core → z = x)
    (hrFar : ∀ z ∈ r.support, z ∈ P.far → z = y) :
    ∃ Q : Tripod M, Q.legLength < P.legLength := by
  classical
  let C := P.centre.append P.tail
  have hxCut := hrCut x r.start_mem_support
  have hxOld : x ∉ (M.image ⊤).verts := fun h => hxCut (P.outer_meets_image hx h)
  have hxC : x ∉ C.support := fun h => hxCut (Or.inr (Or.inr (P.outer_meets_centre hx h)))
  have hySeg : y ∈ (M.path P.edge).support := by
    rw [← P.segment_eq,Walk.mem_support_append_iff,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inl (Or.inl hyL))
  have hyOld : y ∈ (M.image ⊤).verts := Or.inr ⟨P.a,P.b,P.edge,hySeg⟩
  have hy₂ : y ≠ P.x₂ := fun h => hy.2 (Or.inl (Or.inl (Or.inl (Or.inl
    (h.symm ▸ P.middleLeft.end_mem_support)))))
  have hyC : y ∉ C.support := fun h =>
    (P.centre_meets y h hyOld).elim hy₂ (fun he => P.outside_segment (he ▸ hySeg))
  have rOld {z : V} (hz : z ∈ r.support) (h : z ∈ (M.image ⊤).verts) : z = y :=
    hrFar z hz ⟨Or.inl h,fun he => hxOld (hrCore z hz he ▸ h)⟩
  have rCentre {z : V} (hz : z ∈ r.support) (h : z ∈ C.support) : False := by
    have hCore : z ∉ P.core := fun he => hxC (hrCore z hz he ▸ h)
    rcases (Walk.mem_support_append_iff _ _).mp h with hc | ht
    · exact hCore (Or.inl (Or.inr hc))
    · exact hyC (hrFar z hz ⟨Or.inr ht,hCore⟩ ▸ h)
  obtain ⟨t,ht,htSub,w,hwT,hwS,hwOld⟩ := P.exists_route_to_right hx hxCut
  let s := r.reverse.append t
  have hs : s.IsPath := by
    apply append_isPath_of_intersection _ _ hr.reverse ht
    intro z hz hz'
    rw [Walk.support_reverse,List.mem_reverse] at hz
    exact hrCore z hz (P.outer_subset_core ((htSub z hz').1))
  have hsOld (z : V) (hz : z ∈ s.support) (h : z ∈ (M.image ⊤).verts) : z = y ∨ z = P.y₁ := by
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · rw [Walk.support_reverse,List.mem_reverse] at hz
      exact Or.inl (rOld hz h)
    · have ⟨ho,hne₁,hne₃⟩ := htSub z hz
      exact Or.inr ((P.outer_meets_image ho h).resolve_left hne₁ |>.resolve_right hne₃)
  have hsC : s.support.Disjoint C.support := by
    rw [List.disjoint_left]
    intro z hz hzC
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · rw [Walk.support_reverse,List.mem_reverse] at hz
      exact rCentre hz hzC
    · exact (htSub z hz).2.2 (P.outer_meets_centre (htSub z hz).1 hzC)
  let back := P.link.reverse.append P.sideRight
  let pre := back.takeUntil w hwS
  have hwy₁ : P.y₁ ≠ w := fun h => hwOld
    (h ▸ Or.inr ⟨P.a,P.b,P.edge,P.middle_mem_segment (Or.inr P.middleRight.end_mem_support)⟩)
  have hNoY₁ : P.y₁ ∉ pre.support := Walk.endpoint_notMem_support_takeUntil P.linkRight_path hwS hwy₁
  have hw : w ∈ ({z | z ∈ s.support} : Set V) :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inr hwT)
  obtain ⟨u,hu,p,hp,hpSub,hpOnly⟩ := first_hit pre (P.linkRight_path.takeUntil hwS) hw
  let l := p.reverse
  have hSub {z : V} (hz : z ∈ l.support) : z ∈ back.support := by
    rw [Walk.support_reverse,List.mem_reverse] at hz
    exact back.support_takeUntil_subset_support hwS (hpSub z hz)
  have hlOld (z : V) (hz : z ∈ l.support) (h : z ∈ (M.image ⊤).verts) : z = P.y₂ := by
    exact (P.linkRight_meets_image (hSub hz) h).resolve_left (fun he => hNoY₁ (he ▸
      hpSub z (by simpa only [l,Walk.support_reverse,List.mem_reverse] using hz)))
  have hlSide (z : V) (hz : z ∈ l.support) (h : z ∈ s.support) : z = u := by
    rw [Walk.support_reverse,List.mem_reverse] at hz
    exact hpOnly z hz h
  have hlCentre (z : V) (hz : z ∈ l.support) (h : z ∈ C.support) : z = P.y₃ := by
    apply P.outer_meets_centre _ h
    rcases (Walk.mem_support_append_iff _ _).mp (hSub hz) with h' | h'
    · rw [Walk.support_reverse,List.mem_reverse] at h'
      exact Or.inr h'
    · exact Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inr h'))
  have hSegment : (((P.left.takeUntil y hyL).append
      ((P.left.dropUntil y hyL).append P.middleLeft)).append P.middleRight).append P.right =
      M.path P.edge := by
    rw [Walk.append_assoc,P.left.take_spec hyL]
    exact P.segment_eq
  let Q : Tripod M :=
    { P with
      x₁ := y
      x₃ := u
      left := P.left.takeUntil y hyL
      middleLeft := (P.left.dropUntil y hyL).append P.middleLeft
      segment_eq := hSegment
      hx₁₂ := hy₂
      sideLeft := s.takeUntil u hu
      sideRight := s.dropUntil u hu
      link := l
      side_path := by rw [Walk.take_spec]; exact hs
      link_path := hp.reverse
      side_meets := by rw [Walk.take_spec]; exact hsOld
      link_meets := hlOld
      side_centre_disjoint := by rw [Walk.take_spec]; exact hsC
      link_side := by rw [Walk.take_spec]; exact hlSide
      link_centre := hlCentre }
  have hlt := P.left.length_takeUntil_lt_length hyL
    (fun h => hrCut y r.end_mem_support (Or.inl h))
  exact ⟨Q,Nat.add_lt_add_right (Nat.add_lt_add_right hlt _) _⟩

end Paper2.Surfaces.HegdeThomas.Subdivision.Tripod
