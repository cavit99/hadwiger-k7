module

public import Paper2.ExtHT2018.TripodRerouting

/-! A tripod escape that reaches the third leg shortens that leg. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision.Tripod

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
  {M : Subdivision F G} (P : Tripod M)

/-- Reverse the segment and the first side, retaining the same core
and the same third leg. -/
def reverse : Tripod M := by
  let s := P.sideRight.reverse.append P.sideLeft.reverse
  have hs : s = (P.sideLeft.append P.sideRight).reverse := by
    simp only [s,Walk.reverse_append]
  have hm (z : V) : z ∈ s.support ↔ z ∈ (P.sideLeft.append P.sideRight).support := by
    rw [hs,Walk.support_reverse,List.mem_reverse]
  refine {
    a := P.b, b := P.a, edge := P.edge.symm
    x₁ := P.y₁, x₂ := P.x₂, y₁ := P.x₁, y₂ := P.y₂, x₃ := P.x₃, y₃ := P.y₃
    left := P.right.reverse, middleLeft := P.middleRight.reverse
    middleRight := P.middleLeft.reverse, right := P.left.reverse
    segment_eq := ?_
    hx₁₂ := P.hx₂y₁.symm, hx₂y₁ := P.hx₁₂.symm
    sideLeft := P.sideRight.reverse, sideRight := P.sideLeft.reverse
    centre := P.centre, tail := P.tail, link := P.link
    side_path := by
      change s.IsPath
      rw [hs]
      exact P.side_path.reverse
    centre_path := P.centre_path, link_path := P.link_path
    side_meets := fun z hz hz' => (P.side_meets z ((hm z).mp hz) hz').symm
    centre_meets := P.centre_meets, link_meets := P.link_meets
    side_centre_disjoint := List.disjoint_left.mpr (fun z hz hc =>
      List.disjoint_left.mp P.side_centre_disjoint ((hm z).mp hz) hc)
    link_side := fun z hz hz' => P.link_side z hz ((hm z).mp hz')
    link_centre := P.link_centre, outside := P.outside
    outside_segment := ?_ }
  · have h := congrArg (fun r : G.Walk (M.branch P.a) (M.branch P.b) => r.reverse) P.segment_eq
    simpa only [Walk.reverse_append, Walk.append_assoc, M.reverse P.edge] using h
  · simpa only [M.reverse P.edge,Walk.support_reverse,List.mem_reverse] using P.outside_segment

theorem reverse_legLength : P.reverse.legLength = P.legLength := by
  change P.right.reverse.length + P.left.reverse.length + P.tail.length =
    P.left.length + P.right.length + P.tail.length
  simp only [Walk.length_reverse,Nat.add_comm P.right.length P.left.length]

theorem reverse_cut : P.reverse.cut = P.cut := by
  ext z
  change (z = P.y₁ ∨ z = P.x₁ ∨ z = P.y₃) ↔
    (z = P.x₁ ∨ z = P.y₁ ∨ z = P.y₃)
  tauto

theorem reverse_outer : P.reverse.outer = P.outer := by
  ext z
  change (z ∈ (P.sideRight.reverse.append P.sideLeft.reverse).support ∨ z ∈ P.link.support) ↔
    (z ∈ (P.sideLeft.append P.sideRight).support ∨ z ∈ P.link.support)
  rw [← Walk.reverse_append,Walk.support_reverse,List.mem_reverse]

theorem reverse_core : P.reverse.core = P.core := by
  ext z
  simp only [core,reverse,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse,
    Set.mem_union,Set.mem_ofPred_eq]
  tauto

theorem reverse_far : P.reverse.far = P.far := by
  rw [far,P.reverse_core,far]
  rfl

/-- An escape reaching the third leg can replace part of the link and
move the start of that leg towards its outer end. -/
theorem exists_shorter_of_escape_to_tail {x y : V} (hx : x ∈ P.outer)
    (hy : y ∈ P.tail.support) (r : G.Walk x y) (hr : r.IsPath)
    (hrCut : ∀ z ∈ r.support, z ∉ P.cut)
    (hrCore : ∀ z ∈ r.support, z ∈ P.core → z = x)
    (hrFar : ∀ z ∈ r.support, z ∈ P.far → z = y) :
    ∃ Q : Tripod M, Q.legLength < P.legLength := by
  classical
  let S := P.sideLeft.append P.sideRight
  let C := P.centre.append P.tail
  have hxCut := hrCut x r.start_mem_support
  have hyy₃ : y ≠ P.y₃ := fun h => hrCut y r.end_mem_support (Or.inr (Or.inr h))
  have hxC : x ∉ C.support := by
    rcases hx with hs | hl
    · exact fun h => List.disjoint_left.mp P.side_centre_disjoint hs h
    · exact fun h => hxCut (Or.inr (Or.inr (P.link_centre _ hl h)))
  have hxS : x ∉ (M.image ⊤).verts := by
    intro h
    rcases hx with hs | hl
    · exact (P.side_meets x hs h).elim (fun he => hxCut (Or.inl he))
        (fun he => hxCut (Or.inr (Or.inl he)))
    · have he := P.link_meets x hl h
      exact hxC (he.symm ▸ C.end_mem_support)
  have hyC : y ∈ C.support := (Walk.mem_support_append_iff _ _).mpr (Or.inr hy)
  have hyOnly (h : y ∈ (M.image ⊤).verts) : y = P.y₂ :=
    (P.centre_meets y hyC h).resolve_left (fun he =>
      P.centre_path.ne_of_mem_support_of_append hyy₃
        P.centre.start_mem_support hy he.symm)
  have rSide (z : V) (hz : z ∈ r.support) (h : z ∈ S.support) : z = x :=
    hrCore z hz (Or.inl (Or.inl (Or.inr h)))
  have rLink (z : V) (hz : z ∈ r.support) (h : z ∈ P.link.support) : z = x :=
    hrCore z hz (Or.inr h)
  have rCentre (z : V) (hz : z ∈ r.support) (h : z ∈ C.support) : z = y := by
    have hCore : z ∉ P.core := fun he => hxC (hrCore z hz he ▸ h)
    rcases (Walk.mem_support_append_iff _ _).mp h with hc | ht
    · exact (hCore (Or.inl (Or.inr hc))).elim
    · exact hrFar z hz ⟨Or.inr ht,hCore⟩
  have rOld (z : V) (hz : z ∈ r.support) (h : z ∈ (M.image ⊤).verts) : z = P.y₂ := by
    have hCore : z ∉ P.core := fun he => hxS (hrCore z hz he ▸ h)
    have he := hrFar z hz ⟨Or.inl h,hCore⟩
    exact he.trans (hyOnly (he ▸ h))
  have hLink : ∃ w ∈ S.support, ∃ l : G.Walk w y, l.IsPath ∧
      (∀ z ∈ l.support, z ∈ (M.image ⊤).verts → z = P.y₂) ∧
      (∀ z ∈ l.support, z ∈ S.support → z = w) ∧
      ∀ z ∈ l.support, z ∈ C.support → z = y := by
    rcases hx with hs | hl
    · exact ⟨x,hs,r,hr,rOld,rSide,rCentre⟩
    let pre := P.link.takeUntil x hl
    let l := pre.append r
    have hSub {z : V} (hz : z ∈ pre.support) : z ∈ P.link.support :=
      P.link.support_takeUntil_subset_support hl hz
    have hPre : pre.IsPath := P.link_path.takeUntil hl
    have hL : l.IsPath := append_isPath_of_intersection pre r hPre hr
      (fun z hz hz' => rLink z hz' (hSub hz))
    have hxy₃ : x ≠ P.y₃ := fun he => hxCut (Or.inr (Or.inr he))
    have hNoEnd : P.y₃ ∉ pre.support :=
      Walk.endpoint_notMem_support_takeUntil P.link_path hl hxy₃.symm
    refine ⟨P.x₃,(Walk.mem_support_append_iff _ _).mpr (Or.inl P.sideLeft.end_mem_support),
      l,hL,?_,?_,?_⟩
    · intro z hz h
      rcases (Walk.mem_support_append_iff _ _).mp hz with hp | hr'
      · exact P.link_meets z (hSub hp) h
      · exact rOld z hr' h
    · intro z hz h
      rcases (Walk.mem_support_append_iff _ _).mp hz with hp | hr'
      · exact P.link_side z (hSub hp) h
      · have he := rSide z hr' h
        exact he.trans (P.link_side x hl (he ▸ h))
    · intro z hz h
      rcases (Walk.mem_support_append_iff _ _).mp hz with hp | hr'
      · exact (hNoEnd (P.link_centre z (hSub hp) h ▸ hp)).elim
      · exact rCentre z hr' h
  obtain ⟨w,hw,l,hl,hlOld,hlSide,hlC⟩ := hLink
  let Q : Tripod M :=
    { P with
      x₃ := w
      y₃ := y
      sideLeft := S.takeUntil w hw
      sideRight := S.dropUntil w hw
      centre := P.centre.append (P.tail.takeUntil y hy)
      tail := P.tail.dropUntil y hy
      link := l
      side_path := by rw [Walk.take_spec]; exact P.side_path
      centre_path := by rw [← Walk.append_assoc,Walk.take_spec]; exact P.centre_path
      link_path := hl
      side_meets := by rw [Walk.take_spec]; exact P.side_meets
      centre_meets := by rw [← Walk.append_assoc,Walk.take_spec]; exact P.centre_meets
      link_meets := hlOld
      side_centre_disjoint := by rw [Walk.take_spec,← Walk.append_assoc,Walk.take_spec]; exact P.side_centre_disjoint
      link_side := by rw [Walk.take_spec]; exact hlSide
      link_centre := by rw [← Walk.append_assoc,Walk.take_spec]; exact hlC }
  have hlt : (P.tail.dropUntil y hy).length < P.tail.length :=
    P.tail.length_dropUntil_lt_length hy hyy₃
  exact ⟨Q,Nat.add_lt_add_left hlt _⟩

end Paper2.Surfaces.HegdeThomas.Subdivision.Tripod
