module

public import Paper2.ExtNT2016.SameSegmentTunnel
public import Paper2.ExtNT2016.TunnelClosure
public import Paper2.ExtNT2016.SameSegmentPatch

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

private theorem lifted_interior {Z : Set V} {a b : ↥Zᶜ} {u v : V}
    {P : (delete G Z).Walk a b} {Q : G.Walk u v}
    (hu : a.val = u) (hv : b.val = v) (hQ : Q.support = P.support.map Subtype.val) :
    walkInterior Q = Subtype.val '' walkInterior P := by
  subst u
  subst v
  ext x
  constructor
  · rintro ⟨hx, hxa, hxb⟩
    rw [hQ, List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, ⟨hz, fun h => hxa (congrArg Subtype.val h), fun h => hxb (congrArg Subtype.val h)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hza, hzb⟩, rfl⟩
    exact ⟨hQ.symm ▸ List.mem_map.mpr ⟨z, hz, rfl⟩,
      fun h => hza (Subtype.ext h), fun h => hzb (Subtype.ext h)⟩

/-- A sheltered segment escape to the opposite face in the graph with
the hubs deleted yields a seven-clique minor in the original full cast. -/
theorem hasK7Minor_of_sheltered_opposite_face_escape [Finite V]
    (M : FeasibleMould S hubs) (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hc : IsKConnected 6 G) (hS : S.carrier.verts ⊆ (range hubs)ᶜ)
    {e : LadderEdge} {rev : Bool} {d y : ↥(range hubs)ᶜ}
    (T : SameSegmentTripod (restrictLadder S hS) e rev d)
    (A : FaceAllocation (restrictLadder S hS)) (F F' : LadderFace) (hFF' : F ≠ F')
    (hF : F.uses e) (hF' : F'.uses e)
    (hdF : d ∈ F.boundary (restrictLadder S hS)) (hdF' : d ∉ F'.boundary (restrictLadder S hS))
    (hyF' : y ∈ F'.boundary (restrictLadder S hS)) (hyF : y ∉ F.boundary (restrictLadder S hS))
    (hPatch : {x | x ∈ T.first.walk.support} ⊆ A.patchVerts F)
    {k : ℕ} (hk : T.shelters k)
    (Q : (delete G (range hubs)).Walk ((directedPath (restrictLadder S hS) (e, rev)).getVert k) y)
    (hQ : Q.IsPath) (hQoff : walkInterior Q ⊆ (restrictLadder S hS).carrier.vertsᶜ)
    (hQavoid : Disjoint (walkInterior Q) (walkInterior T.first.walk)) : HasK7Minor G := by
  classical
  let old := directedPath (restrictLadder S hS) (e, rev)
  let p := directedPath S (e, rev)
  let f : delete G (range hubs) →g G := (Embedding.induce _).toHom
  obtain ⟨hlen, hpos⟩ : old.length = p.length ∧
      ∀ j, (old.getVert j).val = p.getVert j := restrictLadder_directedPath_data S hS (e, rev)
  have hLift {u v : ↥(range hubs)ᶜ} {a b : V} (W : (delete G (range hubs)).Walk u v)
      (hu : u.val = a) (hv : v.val = b) (hp : W.IsPath)
      (hInt : walkInterior W ⊆ (restrictLadder S hS).carrier.vertsᶜ) :
      ∃ W' : G.Walk a b, W'.IsPath ∧ walkInterior W' = Subtype.val '' walkInterior W ∧
        walkInterior W' ⊆ (S.carrier.verts ∪ range hubs)ᶜ := by
    have hu' : f u = a := hu
    have hv' : f v = b := hv
    let W' : G.Walk a b := (W.map f).copy hu' hv'
    have hW' : W'.support = W.support.map Subtype.val := by
      exact (Walk.support_copy (W.map f) hu' hv').trans (Walk.support_map f W)
    have hWI := lifted_interior hu hv hW'
    refine ⟨W', (Walk.isPath_def _).mpr ?_, hWI, ?_⟩
    · rw [hW']
      exact hp.support_nodup.map Subtype.val_injective
    · intro z hz hzU
      rw [hWI] at hz
      obtain ⟨z', hzW, rfl⟩ := hz
      rcases hzU with hzS | hzH
      · exact hInt hzW ((restrictLadder_mem_carrier S hS z').mpr hzS)
      · exact z'.property hzH
  obtain ⟨P₁, h₁, h₁I, h₁Off⟩ := hLift T.first.walk (hpos _) (hpos _) T.first.isPath
    (fun _ ⟨hx, ha, hb⟩ => T.first.internal_off _ hx ha hb)
  obtain ⟨P₂, h₂, h₂I, h₂Off⟩ := hLift T.second.walk (hpos _) rfl T.second.isPath
    (fun _ ⟨hx, ha, hb⟩ => T.second.internal_off _ hx ha hb)
  obtain ⟨P₄, h₄, h₄I, h₄Off⟩ := hLift Q (hpos k) rfl hQ hQoff
  obtain ⟨a, b, R, hR, hRetired⟩ := bypass_at_directed_indices e rev
    (T.left_lt.trans T.right_lt) (hlen ▸ Nat.le_of_lt_succ T.right.isLt) P₁ h₁ h₁Off
  let U : TunnelSpan S (range hubs) := {
    edge := e
    left := a
    right := b
    reroute := R
    firstFace := F
    secondFace := F'
    faces_ne := hFF'
    first_uses := hF
    second_uses := hF'
    x₂ := p.getVert T.middle.val
    y₂ := d.val
    x₄ := p.getVert k
    y₄ := y.val
    x₂_retired := hRetired T.middle.val T.left_lt T.right_lt
    x₄_retired := hRetired k hk.1 hk.2
    y₂_first := (boundary_restrict hS F d).mp hdF
    y₂_not_second := fun h => hdF' ((boundary_restrict hS F' d).mpr h)
    y₄_second := (boundary_restrict hS F' y).mp hyF'
    y₄_not_first := fun h => hyF ((boundary_restrict hS F y).mpr h)
    P₂ := P₂
    P₄ := P₄
    P₂_path := h₂
    P₄_path := h₄
    P₂_off := h₂Off
    P₄_off := h₄Off
    P₂_avoids_bypass := by
      rw [h₂I, hR, h₁I]
      apply Set.disjoint_left.mpr
      rintro z ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
      have huv : v = u := Subtype.ext he
      exact Set.disjoint_left.mp T.disjoint (huv ▸ hv.1) hu.1
    P₄_avoids_bypass := by
      rw [h₄I, hR, h₁I]
      apply Set.disjoint_left.mpr
      rintro z ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
      have huv : v = u := Subtype.ext he
      exact Set.disjoint_left.mp hQavoid hu (huv ▸ hv)
  }
  refine hasK7Minor_of_tunnel U M hM hc ?_
  intro x hx
  change x ∈ walkInterior R.bypass at hx
  rw [hR, h₁I] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  have hxF : x ∉ F.boundary (restrictLadder S hS) :=
    fun h => T.first.internal_off x hx.1 hx.2.1 hx.2.2 (F.boundary_subset _ h)
  obtain ⟨C, hC, hxC⟩ := (hPatch hx.1).resolve_left hxF
  let D := (exteriorIso S hS).connectedComponentEquiv C
  refine ⟨D, (mappedComponent_mem S hS C x).mp hxC, ?_⟩
  intro w hw
  let w' : ↥(range hubs)ᶜ := ⟨w, hS hw.1⟩
  exact (boundary_restrict hS F w').mp (hC ▸ A.component_feet C ((mappedComponent_attachment S hS C w').mpr hw))

/-- An escape from inside a sheltered span that ends on the ladder
outside the tripod's face gives either a jump or a tunnel. -/
theorem hasK7Minor_of_sheltered_escape_outside_first_face [Finite V]
    (M : FeasibleMould S hubs) (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hc : IsKConnected 6 G) (hS : S.carrier.verts ⊆ (range hubs)ᶜ)
    {e : LadderEdge} {rev : Bool} {d y : ↥(range hubs)ᶜ}
    (T : SameSegmentTripod (restrictLadder S hS) e rev d)
    (A : FaceAllocation (restrictLadder S hS)) (F : LadderFace)
    (hF : F.uses e) (hd : d ∈ F.boundary (restrictLadder S hS))
    (hy : y ∈ (restrictLadder S hS).carrier.verts) (hyF : y ∉ F.boundary (restrictLadder S hS))
    (hPatch : {x | x ∈ T.first.walk.support} ⊆ A.patchVerts F)
    {k : ℕ} (hk : T.shelters k)
    (Q : (delete G (range hubs)).Walk ((directedPath (restrictLadder S hS) (e, rev)).getVert k) y)
    (hQ : Q.IsPath) (hQoff : walkInterior Q ⊆ (restrictLadder S hS).carrier.vertsᶜ)
    (hQavoid : Disjoint (walkInterior Q) (walkInterior T.first.walk)) : HasK7Minor G := by
  let U := restrictLadder S hS
  let p := directedPath U (e, rev)
  let x := p.getVert k
  have hxI : x ∈ U.interior e :=
    segment_middle_interior U e rev (lt_of_le_of_lt (Nat.zero_le _) hk.1)
      (hk.2.trans_le (Nat.le_of_lt_succ T.right.isLt))
  have hxS : x ∈ U.carrier.verts := U.interior_subset e hxI
  have hxF : x ∈ F.boundary U := (face_at_interior U hxI F).mpr hF
  have hxy : x ≠ y := fun h => hyF (h ▸ hxF)
  by_cases hCo : Cofacial U x y
  · obtain ⟨F', hxF', hyF'⟩ := hCo
    have hF' := (face_at_interior U hxI F').mp hxF'
    have hNe : F ≠ F' := fun h => hyF (h.symm ▸ hyF')
    have hdF' : d ∉ F'.boundary U := fun h =>
      T.outside_foot (face_inter_of_shared_segment U e hNe hF hF' ▸
        (show d ∈ F.boundary U ∩ F'.boundary U from ⟨hd, h⟩))
    exact hasK7Minor_of_sheltered_opposite_face_escape M hM hc hS T A F F' hNe hF hF' hd hdF'
      hyF' hyF hPatch hk Q hQ hQoff hQavoid
  · have hChord : ¬ U.carrier.Adj x y := by
      intro h
      rw [LadderSubdivision.carrier, Subgraph.iSup_adj] at h
      obtain ⟨g, hg⟩ := h
      have hx := ((U.path g).mem_verts_toSubgraph).mp (hg.fst_mem)
      have hy := ((U.path g).mem_verts_toSubgraph).mp (hg.snd_mem)
      obtain ⟨F', hF'⟩ : ∃ J : LadderFace, J.uses g := by
        cases g with
        | rim s i => exact ⟨.rim s, rfl⟩
        | rung i => exact ⟨.cell i, Or.inl rfl⟩
      exact hCo ⟨F', ⟨g, hF', hx⟩, ⟨g, hF', hy⟩⟩
    have hJ : LadderJump U := by
      by_cases hOne : Q.length = 1
      · exact ⟨x, y, hCo, Or.inl ⟨hxS, hy, Q.adj_of_length_eq_one hOne, hChord⟩⟩
      · have hLn : 1 < Q.length := by
          have h₀ : 0 < Q.length := Nat.pos_of_ne_zero (fun h => hxy ((Walk.length_eq_zero_iff.mp h).eq))
          omega
        let P : OffLadderPath U x y :=
          ⟨Q, hQ, hxS, hy, fun h => hxy h.eq, fun z hz hzx hzy => hQoff ⟨hz, hzx, hzy⟩,
            fun _ => hChord⟩
        obtain ⟨C, _, hxC, hyC⟩ := path_interior_component P hLn
        exact ⟨x, y, hCo, Or.inr ⟨C, hxC, hyC⟩⟩
    exact hasK7Minor_of_jump_off_hubs M ((ladderOffHubs_eq_restrict S hubs M hS).symm ▸ hJ)

end Paper2.ExtNT2016
