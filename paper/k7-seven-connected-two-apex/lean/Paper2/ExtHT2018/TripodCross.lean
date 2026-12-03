module

public import Paper2.ExtHT2018.TripodBridge
public import Paper2.ExtHT2018.SegmentTraversal
public import Paper2.ExtHT2018.SegmentFactor
public import Paper2.ExtHT2018.SegmentProjection
public import Paper2.ExtHT2018.NormaliseSameSegment

/-! An escape beyond the three legs gives an off-segment arm of a
facial cross formed by the two sides of the tripod. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision.Tripod

open SimpleGraph Set GraphMinor

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
  {M : Subdivision F G} (P : Tripod M)

private theorem exists_clean_arm_of_escape {x y : V} (hx : x ∈ P.outer)
    (r : G.Walk x y) (hr : r.IsPath)
    (hrCut : ∀ z ∈ r.support, z ∉ P.cut)
    (hrCore : ∀ z ∈ r.support, z ∈ P.core → z = x)
    (hrTail : ∀ z ∈ r.support, z ∈ P.tail.support → False)
    (hrS : ∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = y) :
    ∃ (w : V) (s : G.Walk w y), s.IsPath ∧
      w ∈ (P.sideLeft.append P.sideRight).support ∧ w ∉ (M.image ⊤).verts ∧
      (∀ z ∈ s.support, z ∈ (P.sideLeft.append P.sideRight).support → z = w) ∧
      (∀ z ∈ s.support, z ∈ (M.image ⊤).verts → z = y) ∧
      s.support.Disjoint (P.centre.append P.tail).support := by
  classical
  let p := P.sideLeft.append P.sideRight
  let q := P.centre.append P.tail
  have hxCut := hrCut x r.start_mem_support
  have rP (z : V) (hz : z ∈ r.support) (hp : z ∈ p.support) : z = x :=
    hrCore z hz (P.outer_subset_core (Or.inl hp))
  have hrDis : r.support.Disjoint q.support := by
    rw [List.disjoint_left]
    intro z hz hq
    rcases (Walk.mem_support_append_iff _ _).mp hq with hc | ht
    · have he := hrCore z hz (Or.inl (Or.inr hc))
      exact hxCut (Or.inr (Or.inr (P.outer_meets_centre hx (he ▸ hq))))
    · exact hrTail z hz ht
  rcases hx with hSide | hLink
  · exact ⟨x,r,hr,hSide,fun h => hxCut (P.outer_meets_image (Or.inl hSide) h),rP,hrS,hrDis⟩
  · let pre := P.link.takeUntil x hLink
    let s := pre.append r
    have hx₃ : P.x₃ ∈ p.support :=
      (Walk.mem_support_append_iff _ _).mpr (Or.inl P.sideLeft.end_mem_support)
    have hx₃S : P.x₃ ∉ (M.image ⊤).verts := by
      intro h
      have he := P.link_meets _ P.link.start_mem_support h
      exact List.disjoint_left.mp P.side_centre_disjoint hx₃ (he.symm ▸ q.end_mem_support)
    have hsub {z : V} (hz : z ∈ pre.support) : z ∈ P.link.support :=
      P.link.support_takeUntil_subset_support hLink hz
    have hpreNo : P.y₃ ∉ pre.support := Walk.endpoint_notMem_support_takeUntil P.link_path hLink
      (fun h => hxCut (Or.inr (Or.inr h.symm)))
    have hpreDis {z : V} (hz : z ∈ pre.support) (h : z ∈ q.support) : False :=
      hpreNo (P.link_centre z (hsub hz) h ▸ hz)
    have hs : s.IsPath := append_isPath_of_intersection _ _ (P.link_path.takeUntil hLink) hr
      (fun z hz hz' => hrCore z hz' (Or.inr (hsub hz)))
    refine ⟨P.x₃,s,hs,hx₃,hx₃S,?_,?_,?_⟩
    · intro z hz hp
      rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
      · exact P.link_side z (hsub h) hp
      · have he := rP z h hp
        exact he.trans (P.link_side x hLink (he ▸ hp))
    · intro z hz hOld
      rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
      · exact (hpreDis h ((P.link_meets z (hsub h) hOld).symm ▸ q.end_mem_support)).elim
      · exact hrS z h hOld
    · rw [List.disjoint_left]
      intro z hz hq
      exact ((Walk.mem_support_append_iff _ _).mp hz).elim
        (fun h => hpreDis h hq) (fun h => List.disjoint_left.mp hrDis h hq)

private theorem exists_oriented_cross [Finite U] [Finite V] {C : F.Subgraph}
    (hC : IsCircuit C) (he : C.Adj P.a P.b) (hy₂ : P.y₂ ∈ (M.image C).verts) :
    ∃ R : G.Walk P.x₁ P.x₁, R.IsCycle ∧ R.toSubgraph = M.image C ∧
      HP25.IsCrossing G R.support.dropLast (P.sideLeft.append P.sideRight) (P.centre.append P.tail) ∧
      ∀ i j : ℕ, R.support.dropLast[i]? = some P.x₁ → R.support.dropLast[j]? = some P.y₁ →
        ∀ m z, i ≤ m → m ≤ j → R.support.dropLast[m]? = some z →
          z ∈ (M.path P.edge).support := by
  classical
  let T := P.middleLeft.append P.middleRight
  have hs : (P.left.append T).append P.right = M.path P.edge := by
    simpa only [T,Walk.append_assoc] using P.segment_eq
  have hPath : ((P.left.append T).append P.right).IsPath := hs.symm ▸ M.isPath P.edge
  have hT : T.IsPath := hPath.of_append_left.of_append_right
  have hxy := P.first_feet_ne
  have hSeg : (M.path P.edge).toSubgraph ≤ M.image C :=
    ⟨fun _ h => Or.inr ⟨P.a,P.b,he,(Walk.mem_verts_toSubgraph _).mp h⟩,
      fun _ _ h => ⟨P.a,P.b,he,h⟩⟩
  have hSub : T.toSubgraph ≤ M.image C := by
    apply le_trans _ hSeg
    rw [← hs,Walk.toSubgraph_append (P.left.append T) P.right,Walk.toSubgraph_append P.left T]
    exact le_sup_right.trans le_sup_left
  obtain ⟨B,hR,hRC⟩ := (M.image_isCircuit hC).exists_cycle_starting_with_path T hT hSub hxy
  let R := T.append B
  have h₁ : 0 < P.middleLeft.length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := P.middleLeft) P.hx₁₂)
  have h₂ : P.middleLeft.length < T.length := by
    have hpos : 0 < P.middleRight.length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := P.middleRight) P.hx₂y₁)
    simp only [T,Walk.length_append]
    omega
  have get {n : ℕ} {z : V} (hn : n < R.length) (h : R.getVert n = z) :
      R.support.dropLast[n]? = some z := by
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by simpa [Walk.length_support] using hn,?_⟩
    simpa only [List.getElem_dropLast,Walk.support_getElem_eq_getVert] using h
  have getT {n : ℕ} {z : V} (hn : n ≤ T.length) (h : T.getVert n = z) :
      R.support.dropLast[n]? = some z := cycle_initial_path_mark T B hxy hn h
  have hx₁ : R.support.dropLast[0]? = some P.x₁ := getT (Nat.zero_le _) T.getVert_zero
  have hx₂ : R.support.dropLast[P.middleLeft.length]? = some P.x₂ := by
    apply getT h₂.le
    simp only [T,Walk.getVert_append,lt_irrefl,ite_false,Nat.sub_self,Walk.getVert_zero]
  have hy₁ : R.support.dropLast[T.length]? = some P.y₁ := getT le_rfl T.getVert_length
  have hy₂' : P.y₂ ∈ R.support := (Walk.mem_verts_toSubgraph _).mp (hRC.symm ▸ hy₂)
  obtain ⟨k,hk,hkL⟩ := Walk.mem_support_iff_exists_getVert.mp hy₂'
  have hkLt : k < R.length := by
    apply lt_of_le_of_ne hkL
    intro he'
    have hyx : P.y₂ = P.x₁ := hk.symm.trans (he'.symm ▸ R.getVert_length)
    exact P.outside_segment (hyx.symm ▸ P.middle_mem_segment (Or.inl P.middleLeft.start_mem_support))
  have hkGet := get hkLt hk
  have hkPos : T.length < k := by
    apply lt_of_not_ge
    intro h
    have hmem := (cycle_initial_path_index T B hR hxy hkGet).1.mpr h
    exact P.outside_segment (P.middle_mem_segment ((Walk.mem_support_append_iff _ _).mp hmem))
  have top (z : V) (hz : z ∈ R.support.dropLast) : z ∈ (M.image ⊤).verts :=
    (M.image_le_top C).1 (hRC ▸ (Walk.mem_verts_toSubgraph R).mpr (List.mem_of_mem_dropLast hz))
  have mem {n : ℕ} {z : V} (h : R.support.dropLast[n]? = some z) : z ∈ R.support.dropLast :=
    List.mem_iff_getElem?.mpr ⟨n,h⟩
  have hp : HP25.IsTPath G R.support.dropLast (P.sideLeft.append P.sideRight) := by
    refine ⟨P.side_path,mem hx₁,mem hy₁,fun z hz h₁ h₂ => ?_⟩
    have hn : z ∉ R.support.dropLast := fun h => (P.side_meets z hz (top z h)).elim h₁ h₂
    exact ⟨hn,hn⟩
  have hq : HP25.IsTPath G R.support.dropLast (P.centre.append P.tail) := by
    refine ⟨P.centre_path,mem hx₂,mem hkGet,fun z hz h₁ h₂ => ?_⟩
    have hn : z ∉ R.support.dropLast := fun h => (P.centre_meets z hz (top z h)).elim h₁ h₂
    exact ⟨hn,hn⟩
  refine ⟨R,hR,hRC,⟨⟨0,_,_,k,h₁,h₂,hkPos,hx₁,hx₂,hy₁,hkGet⟩,hp,hq,P.side_centre_disjoint⟩,?_⟩
  intro _ j _ hj m z _ hm hz
  have hj' : j = T.length :=
    (hR.nodup_dropLast_support.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1).mp
      (hj.trans hy₁.symm)
  have hzT := (cycle_initial_path_index T B hR hxy hz).1.mpr (hm.trans hj'.le)
  exact P.middle_mem_segment ((Walk.mem_support_append_iff _ _).mp hzT)

/-- Escape from a tripod of minimum total leg length, put all relevant
attachments on a single disk, and normalise the resulting cross. -/
theorem exists_weakly_free_cross_or_split [Finite U] [Finite V]
    (hG : WeaklyFourConnected G) (hsize : 5 ≤ Nat.card U)
    (hdeg : ∀ a : U, 3 ≤ (F.neighborSet a).ncard) {D : Disks F}
    (hC : ∀ C ∈ D, IsCircuit C)
    (hInd : ∀ C ∈ D, ∀ ⦃a b : U⦄, a ∈ C.verts → b ∈ C.verts → F.Adj a b → C.Adj a b)
    (hAssign : ∀ M : Subdivision F G, ∀ (B : G.Subgraph), IsBridge (M.image ⊤) B →
      ∃ C ∈ D, B.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts)
    (h : ∃ M : Subdivision F G, Nonempty (Tripod M)) :
    (∃ (N : Subdivision F G) (C : F.Subgraph), C ∈ D ∧ N.HasCleanWeaklyFreeCross C) ∨
    ∃ a : U, (∃ S : Split F a, IsMinor S.graph G) ∨
      (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  obtain ⟨M,P,x,y,hx,hy,hySeg,hyCentre,r,hr,hCut,hCore,hTail,hOld⟩ :=
    exists_escape_beyond_legs hG hsize h
  obtain ⟨B,hB⟩ := P.exists_bridge_of_escape hx hy r hr hOld
  obtain ⟨C,hCD,hFace⟩ := hAssign M B.val B.property
  have hFeet := hB.trans hFace
  have hx₁ : P.x₁ ∈ (M.image C).verts := hFeet (Or.inl rfl)
  have hy₁ : P.y₁ ∈ (M.image C).verts := hFeet (Or.inr (Or.inl rfl))
  have hy₂ : P.y₂ ∈ (M.image C).verts := hFeet (Or.inr (Or.inr (Or.inl rfl)))
  have hyC : y ∈ (M.image C).verts := hFeet (Or.inr (Or.inr (Or.inr rfl)))
  have he := P.segment_adj_of_feet (hInd C hCD) hx₁ hy₁
  obtain ⟨R,hR,hRC,hCross,hInt⟩ := P.exists_oriented_cross (hC C hCD) he hy₂
  obtain ⟨w,s,hs,hw,hwS,hsP,hsS,hsD⟩ := P.exists_clean_arm_of_escape hx r hr
    hCut hCore hTail hOld
  have hy₂ne : y ≠ P.y₂ := fun he => hyCentre (he.symm ▸ (P.centre.append P.tail).end_mem_support)
  rcases M.normalise_cross_with_off_segment_arm (hC C hCD) hdeg R hR hRC he
    P.left P.middleLeft P.middleRight P.right P.segment_eq
    (P.sideLeft.append P.sideRight) (P.centre.append P.tail) hCross P.first_feet_ne
    P.outside_segment P.side_meets P.centre_meets
    s hs hw hwS hyC hySeg hy₂ne hsP hsS hsD hInt with hWeak | hMinor
  · exact Or.inl ⟨M,C,hCD,hWeak⟩
  · exact Or.inr hMinor

end Paper2.Surfaces.HegdeThomas.Subdivision.Tripod
