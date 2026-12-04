module

public import Paper2.ExtHT2018.TripodRerouting

/-! Exchange the two centres of a tripod by replacing one segment. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision.Tripod

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
  {M : Subdivision F G} (P : Tripod M)

/-- Replacing the middle interval by the first side exchanges the two
centres. The two outer pieces and the leg ending at the off-segment
foot retain their lengths. -/
theorem exists_swap :
    ∃ (N : Subdivision F G) (Q : Tripod N),
      Q.legLength = P.legLength ∧ Q.cut = P.cut ∧ Q.core = P.core ∧ Q.far = P.far ∧
      (∀ z ∈ P.core, z ∉ P.outer → z ∈ Q.outer) := by
  let m := P.middleLeft.append P.middleRight
  let s := P.sideLeft.append P.sideRight
  let c := P.centre.append P.tail
  let new := (P.left.append s).append P.right
  have hOldEq : (P.left.append m).append P.right = M.path P.edge := by
    simpa only [m,Walk.append_assoc] using P.segment_eq
  have hOld : ((P.left.append m).append P.right).IsPath := hOldEq.symm ▸ M.isPath P.edge
  have hm : m.IsPath := hOld.of_append_left.of_append_right
  have hx₁y₁ : P.x₁ ≠ P.y₁ := by
    intro h
    have hx : P.x₂ ∈ m.support := (Walk.mem_support_append_iff _ _).mpr
      (Or.inl P.middleLeft.end_mem_support)
    rw [Walk.nil_iff_support_eq.mp (hm.nil_iff_eq.mpr h),List.mem_singleton] at hx
    exact P.hx₁₂ hx.symm
  have segLeft {z : V} (hz : z ∈ P.left.support) : z ∈ (M.path P.edge).support := by
    rw [← P.segment_eq,Walk.mem_support_append_iff,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inl (Or.inl hz))
  have segRight {z : V} (hz : z ∈ P.right.support) : z ∈ (M.path P.edge).support := by
    rw [← P.segment_eq,Walk.mem_support_append_iff]
    exact Or.inr hz
  have segMid {z : V} (hz : z ∈ m.support) : z ∈ (M.path P.edge).support :=
    P.middle_mem_segment ((Walk.mem_support_append_iff _ _).mp hz)
  have old {z : V} (hz : z ∈ (M.path P.edge).support) : z ∈ (M.image ⊤).verts :=
    Or.inr ⟨P.a,P.b,P.edge,hz⟩
  have leftMid {z : V} (hz : z ∈ P.left.support) (hm' : z ∈ m.support) : z = P.x₁ := by
    by_contra h
    exact hOld.of_append_left.ne_of_mem_support_of_append h hz hm' rfl
  have midRight {z : V} (hm' : z ∈ m.support) (hz : z ∈ P.right.support) : z = P.y₁ := by
    by_contra h
    exact hOld.ne_of_mem_support_of_append h
      ((Walk.mem_support_append_iff _ _).mpr (Or.inr hm')) hz rfl
  have onlySide {z : V} (hs : z ∈ s.support) (hz : z ∈ (M.path P.edge).support) :
      z = P.x₁ ∨ z = P.y₁ := P.side_meets z hs (old hz)
  have newPath : new.IsPath := by
    refine append_isPath_of_intersection _ _ ?_ hOld.of_append_right ?_
    · apply append_isPath_of_intersection _ _ hOld.of_append_left.of_append_left P.side_path
      intro z hz hs
      exact (onlySide hs (segLeft hz)).resolve_right (fun h =>
        hx₁y₁ ((leftMid hz (h.symm ▸ m.end_mem_support)).symm.trans h))
    · intro z hz hr
      rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
      · by_contra h
        exact hOld.ne_of_mem_support_of_append h
          ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz)) hr rfl
      · exact (onlySide hz (segRight hr)).resolve_left (fun h =>
          hx₁y₁ (h.symm.trans (midRight (h.symm ▸ m.start_mem_support) hr)))
  have newOld {z : V} (hz : z ∈ new.support) (hz' : z ∈ (M.image ⊤).verts) :
      z ∈ (M.path P.edge).support := by
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
      · exact segLeft hz
      · exact (P.side_meets z hz hz').elim (fun h => h.symm ▸ segLeft P.left.end_mem_support)
          (fun h => h.symm ▸ segRight P.right.start_mem_support)
    · exact segRight hz
  obtain ⟨N,hbranch,hnew,_,hnewGraph,hother⟩ :=
    M.exists_replaceSegment_exact new P.edge newPath (by
      intro z hz hbad
      rcases hbad with ⟨i,rfl⟩ | ⟨u,v,e,he,hz'⟩
      · exact (M.no_inner_branch P.edge i (newOld hz (Or.inl ⟨i,trivial,rfl⟩))).imp
          (congrArg M.branch) (congrArg M.branch)
      · obtain ⟨i,hi,hie,_⟩ := M.disjoint_paths P.edge e he.symm
          z (newOld hz (Or.inr ⟨u,v,e,hz'⟩)) hz'
        exact hie.imp (fun h => hi.trans (congrArg M.branch h)) (fun h => hi.trans (congrArg M.branch h)))
  have image {z : V} (hz : z ∈ (N.image ⊤).verts) : z ∈ (M.image ⊤).verts ∨ z ∈ s.support := by
    rcases hz with ⟨i,_,rfl⟩ | ⟨u,v,e,h⟩
    · exact Or.inl (Or.inl ⟨i,trivial,congrArg (fun e : U ↪ V => e i) hbranch.symm⟩)
    have hh := (Walk.mem_verts_toSubgraph _).mpr h
    by_cases he : s(u,v) = s(P.a,P.b)
    · rw [hnewGraph e he] at hh
      rcases (Walk.mem_support_append_iff _ _).mp ((Walk.mem_verts_toSubgraph _).mp hh) with hs | hr
      · exact ((Walk.mem_support_append_iff _ _).mp hs).imp (fun h => old (segLeft h)) id
      · exact Or.inl (old (segRight hr))
    · rw [hother e he] at hh
      exact Or.inl (Or.inr ⟨u,v,e,(Walk.mem_verts_toSubgraph _).mp hh⟩)
  have onMid_branch {z : V} (hz : z ∈ m.support)
      (he : z = M.branch P.a ∨ z = M.branch P.b) : z = P.x₁ ∨ z = P.y₁ := by
    rcases he with he | he
    · exact Or.inl (leftMid (he.symm ▸ P.left.start_mem_support) hz)
    · exact Or.inr (midRight hz (he.symm ▸ P.right.end_mem_support))
  have midMeets {z : V} (hm' : z ∈ m.support) (hz : z ∈ (N.image ⊤).verts) :
      z = P.x₁ ∨ z = P.y₁ := by
    rcases hz with ⟨i,_,rfl⟩ | ⟨u,v,e,hh⟩
    · have he : N.branch i = M.branch i := congrArg (fun f : U ↪ V => f i) hbranch
      exact onMid_branch hm' ((M.no_inner_branch P.edge i (he ▸ segMid hm')).imp
        (fun e => he.trans (congrArg M.branch e)) (fun e => he.trans (congrArg M.branch e)))
    have hh := (Walk.mem_verts_toSubgraph _).mpr hh
    by_cases he : s(u,v) = s(P.a,P.b)
    · rw [hnewGraph e he] at hh
      rcases (Walk.mem_support_append_iff _ _).mp ((Walk.mem_verts_toSubgraph _).mp hh) with hl | hr
      · rcases (Walk.mem_support_append_iff _ _).mp hl with hl | hs
        · exact Or.inl (leftMid hl hm')
        · exact onlySide hs (segMid hm')
      · exact Or.inr (midRight hm' hr)
    · rw [hother e he] at hh
      obtain ⟨i,hi,hh,_⟩ := M.disjoint_paths P.edge e (fun h => he h.symm) z (segMid hm')
        ((Walk.mem_verts_toSubgraph _).mp hh)
      exact onMid_branch hm' (hh.imp (fun h => hi.trans (congrArg M.branch h))
        (fun h => hi.trans (congrArg M.branch h)))
  have h2N : P.x₂ ∉ (N.image ⊤).verts := by
    intro h
    exact (midMeets ((Walk.mem_support_append_iff _ _).mpr (Or.inl P.middleLeft.end_mem_support)) h).elim
      P.hx₁₂.symm P.hx₂y₁
  have h3x₁ : P.x₁ ≠ P.x₃ := by
    intro he
    have h := P.link_meets P.x₃ P.link.start_mem_support (he ▸ old (segLeft P.left.end_mem_support))
    exact P.outside_segment (h ▸ he ▸ segLeft P.left.end_mem_support)
  have h3y₁ : P.x₃ ≠ P.y₁ := by
    intro he
    have h := P.link_meets P.x₃ P.link.start_mem_support (he.symm ▸ old (segRight P.right.start_mem_support))
    exact P.outside_segment (h ▸ he.symm ▸ segRight P.right.start_mem_support)
  have h2y₃ : P.x₂ ≠ P.y₃ := by
    intro he
    have hs := segMid ((Walk.mem_support_append_iff _ _).mpr (Or.inl P.middleLeft.end_mem_support))
    have h := P.link_meets P.y₃ P.link.end_mem_support (he ▸ old hs)
    exact P.outside_segment (h ▸ he ▸ hs)
  have tailNot₂ : P.x₂ ∉ P.tail.support := fun h =>
    P.centre_path.ne_of_mem_support_of_append h2y₃ P.centre.start_mem_support h rfl
  have avoidS {z : V} (hz : z ∈ c.support) : z ∉ s.support :=
    fun h => List.disjoint_left.mp P.side_centre_disjoint h hz
  have tail_old {z : V} (hz : z ∈ P.tail.support) (h : z ∈ (M.image ⊤).verts) : z = P.y₂ :=
    (P.centre_meets _ ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz)) h).resolve_left
      (fun e => tailNot₂ (e ▸ hz))
  have hy₂ : P.y₂ ∈ (N.image ⊤).verts := by
    rcases P.outside with ⟨i,_,hi⟩ | ⟨u,v,e,hh⟩
    · exact Or.inl ⟨i,trivial,(congrArg (fun f : U ↪ V => f i) hbranch).trans hi⟩
    · have he : s(u,v) ≠ s(P.a,P.b) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact P.outside_segment hh
        · exact P.outside_segment (by simpa only [M.reverse P.edge,Walk.support_reverse,List.mem_reverse] using hh)
      exact Or.inr ⟨u,v,e,(Walk.mem_verts_toSubgraph _).mp
        ((hother e he).symm ▸ (Walk.mem_verts_toSubgraph _).mpr hh)⟩
  have hy₂seg : P.y₂ ∉ (N.path P.edge).support := by
    intro h
    have h := (Walk.mem_verts_toSubgraph _).mpr h
    rw [hnewGraph P.edge rfl] at h
    exact P.outside_segment (newOld ((Walk.mem_verts_toSubgraph _).mp h) P.outside)
  have heA := congrArg (fun f : U ↪ V => f P.a) hbranch
  have heB := congrArg (fun f : U ↪ V => f P.b) hbranch
  let Q : Tripod N := {
    a := P.a, b := P.b, edge := P.edge
    x₁ := P.x₁, x₂ := P.x₃, y₁ := P.y₁, y₂ := P.y₂, x₃ := P.x₂, y₃ := P.y₃
    left := P.left.copy heA.symm rfl
    middleLeft := P.sideLeft
    middleRight := P.sideRight
    right := P.right.copy rfl heB.symm
    segment_eq := by
      rw [← Walk.append_assoc (P.left.copy heA.symm rfl) P.sideLeft P.sideRight]
      change ((P.left.copy heA.symm rfl).append s).append
        (P.right.copy rfl heB.symm) = N.path P.edge
      conv_lhs => rw [← Walk.copy_rfl_rfl s,Walk.append_copy_copy,Walk.append_copy_copy]
      change (N.path P.edge).copy heA heB = new at hnew
      change new.copy heA.symm heB.symm = N.path P.edge
      rw [← hnew,Walk.copy_copy,Walk.copy_rfl_rfl]
    hx₁₂ := h3x₁
    hx₂y₁ := h3y₁
    sideLeft := P.middleLeft
    sideRight := P.middleRight
    centre := P.link
    tail := P.tail
    link := P.centre
    side_path := hm
    centre_path := append_isPath_of_intersection _ _ P.link_path P.centre_path.of_append_right
      (fun z hz ht => P.link_centre _ hz ((Walk.mem_support_append_iff _ _).mpr (Or.inr ht)))
    link_path := P.centre_path.of_append_left
    side_meets := fun _ h => midMeets h
    centre_meets := by
      intro z hz hzN
      rcases (Walk.mem_support_append_iff _ _).mp hz with hL | hT
      · rcases image hzN with hO | hS
        · exact Or.inr (P.link_meets z hL hO)
        · exact Or.inl (P.link_side z hL hS)
      · exact Or.inr (tail_old hT ((image hzN).resolve_right
          (avoidS ((Walk.mem_support_append_iff _ _).mpr (Or.inr hT)))))
    link_meets := by
      intro z hz hzN
      have hzC : z ∈ c.support := (Walk.mem_support_append_iff _ _).mpr (Or.inl hz)
      exact (P.centre_meets z hzC ((image hzN).resolve_right (avoidS hzC))).resolve_left
        (fun h => h2N (h ▸ hzN))
    side_centre_disjoint := by
      rw [List.disjoint_left]
      intro z hz hQ
      rcases (Walk.mem_support_append_iff _ _).mp hQ with hL | hT
      · exact P.outside_segment ((P.link_meets z hL (old (segMid hz))) ▸ segMid hz)
      · exact P.outside_segment ((tail_old hT (old (segMid hz))) ▸ segMid hz)
    link_side := by
      intro z hz hm'
      exact (P.centre_meets z ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz)) (old (segMid hm'))).resolve_right
        (fun h => P.outside_segment (h ▸ segMid hm'))
    link_centre := by
      intro z hz h'
      rcases (Walk.mem_support_append_iff _ _).mp h' with hL | hT
      · exact P.link_centre _ hL ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz))
      · by_contra hne
        exact P.centre_path.ne_of_mem_support_of_append hne hz hT rfl
    outside := hy₂
    outside_segment := hy₂seg }
  have hCore : Q.core = P.core := by
    ext z
    simp only [core,Q,Set.mem_union,Set.mem_ofPred_eq,Walk.mem_support_append_iff]
    tauto
  have hFar : Q.far = P.far := by
    ext z
    rw [far,far,hCore]
    constructor
    · rintro ⟨hz | hz,hOut⟩
      · have hzOld := (image hz).resolve_right (fun h => hOut (Or.inl (Or.inl (Or.inr h))))
        exact ⟨Or.inl hzOld,hOut⟩
      · exact ⟨Or.inr hz,hOut⟩
    · rintro ⟨(⟨i,_,hi⟩ | ⟨u,v,e,he⟩) | hz,hOut⟩
      · exact ⟨Or.inl (Or.inl ⟨i,trivial,
          (congrArg (fun f : U ↪ V => f i) hbranch).trans hi⟩),hOut⟩
      · have oldSub := (Walk.mem_verts_toSubgraph _).mpr he
        have newMem : z ∈ (N.path e).toSubgraph.verts := by
          by_cases hEq : s(u,v) = s(P.a,P.b)
          · rw [hnewGraph e hEq]
            have oldMem : z ∈ (M.path P.edge).support := by
              rcases Sym2.eq_iff.mp hEq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact he
              · simpa only [M.reverse P.edge,Walk.support_reverse,List.mem_reverse] using he
            rw [← hOldEq,Walk.mem_support_append_iff,Walk.mem_support_append_iff] at oldMem
            apply (Walk.mem_verts_toSubgraph _).mpr
            rcases oldMem with (hl | hm') | hr
            · exact (Walk.mem_support_append_iff _ _).mpr (Or.inl
                ((Walk.mem_support_append_iff _ _).mpr (Or.inl hl)))
            · rcases (Walk.mem_support_append_iff _ _).mp hm' with h | h
              · exact (hOut (Or.inl (Or.inl (Or.inl (Or.inl h))))).elim
              · exact (hOut (Or.inl (Or.inl (Or.inl (Or.inr h))))).elim
            · exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hr)
          · rwa [hother e hEq]
        exact ⟨Or.inl (Or.inr ⟨u,v,e,(Walk.mem_verts_toSubgraph _).mp newMem⟩),hOut⟩
      · exact ⟨Or.inr hz,hOut⟩
  refine ⟨N,Q,by simp [Q,legLength,Walk.length_copy],rfl,hCore,hFar,?_⟩
  intro z hz ho
  simp only [core,outer,Q,Set.mem_union,Set.mem_ofPred_eq,Walk.mem_support_append_iff] at hz ho ⊢
  tauto

/-- A minimum tripod in a weakly four-connected graph has an escape
from the side outside the segment or from its link. -/
theorem exists_minimum_with_outer_escape [Finite U] [Finite V] (hG : WeaklyFourConnected G)
    (hsize : 5 ≤ Nat.card U) (h : ∃ M : Subdivision F G, Nonempty (Tripod M)) :
    ∃ (N : Subdivision F G) (Q : Tripod N),
      (∀ (N' : Subdivision F G) (Q' : Tripod N'), Q.legLength ≤ Q'.legLength) ∧
      ∃ (x y : V), x ∈ Q.outer ∧ y ∈ Q.far ∧
        ∃ r : G.Walk x y, r.IsPath ∧
          (∀ z ∈ r.support, z ∉ Q.cut) ∧
          (∀ z ∈ r.support, z ∈ Q.core → z = x) ∧
          (∀ z ∈ r.support, z ∈ Q.far → z = y) := by
  obtain ⟨N,Q,hmin⟩ := Tripod.exists_minimum h
  obtain ⟨x,y,hx,hy,r,hr,hCut,hCore,hFar⟩ := Q.exists_escape hG hsize
  by_cases hOuter : x ∈ Q.outer
  · exact ⟨N,Q,hmin,x,y,hOuter,hy,r,hr,hCut,hCore,hFar⟩
  · obtain ⟨N',Q',hLength,hQcut,hQcore,hQfar,hSides⟩ := Q.exists_swap
    exact ⟨N',Q',hLength.symm ▸ hmin,x,y,hSides x hx.1 hOuter,hQfar.symm ▸ hy,r,hr,
      hQcut.symm ▸ hCut,hQcore.symm ▸ hCore,hQfar.symm ▸ hFar⟩

end Paper2.Surfaces.HegdeThomas.Subdivision.Tripod
