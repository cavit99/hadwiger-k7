module

public import Paper2.ExtNT2016.CrossLift
public import Paper2.ExtNT2016.RigidReduction

/-! Follow a rigid component from the interior of a crossing path.
This is the bridge part of Norin–Thomas (4.2), Claim (3). -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- A shortest path within a connected induced graph between two
nonempty sets has no internal vertex in either set. -/
theorem core_connector {D A B : Set V} (hD : (G.induce D).Connected)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAD : A ⊆ D) (hBD : B ⊆ D) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧
      (∀ x ∈ p.support, x ∈ D) ∧
      (∀ x ∈ p.support, x ≠ a → x ∉ A) ∧
      ∀ x ∈ p.support, x ≠ b → x ∉ B := by
  classical
  let H := G.induce D
  let f : H →g G := (Embedding.induce D).toHom
  let P (n : ℕ) := ∃ (a b : D), a.val ∈ A ∧ b.val ∈ B ∧
    ∃ p : H.Walk a b, p.IsPath ∧ p.length = n
  have hex : ∃ n, P n := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain ⟨p⟩ := hD.preconnected ⟨a, hAD ha⟩ ⟨b, hBD hb⟩
    exact ⟨p.toPath.val.length, ⟨a, hAD ha⟩, ⟨b, hBD hb⟩, ha, hb,
      p.toPath.val, p.toPath.property, rfl⟩
  obtain ⟨a, b, ha, hb, p, hp, hn⟩ := Nat.find_spec hex
  let q : G.Walk a.val b.val := p.map f
  have hq : q.support = p.support.map Subtype.val := p.support_map f
  refine ⟨a.val, ha, b.val, hb, q, hp.map Subtype.val_injective, ?_, ?_, ?_⟩
  · intro x hx
    rw [hq] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  · intro x hx hxa hxA
    rw [hq] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have h₀ : j ≠ 0 := by
      rintro rfl
      exact hxa (congrArg Subtype.val (hj.symm.trans p.getVert_zero))
    have hs : P (p.drop j).length :=
      ⟨p.getVert j, b, hj.symm ▸ hxA, hb, p.drop j, hp.drop j, rfl⟩
    have hmin := Nat.find_min' hex hs
    rw [← hn, Walk.drop_length] at hmin
    omega
  · intro x hx hxb hxB
    rw [hq] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have hL : j ≠ p.length := by
      rintro rfl
      exact hxb (congrArg Subtype.val (hj.symm.trans p.getVert_length))
    have hs : P (p.take j).length :=
      ⟨a, p.getVert j, ha, hj.symm ▸ hxB, p.take j, hp.take j, rfl⟩
    have hmin := Nat.find_min' hex hs
    rw [← hn, Walk.take_length, min_eq_left hjle] at hmin
    omega

private theorem path_interior_at {u v : V} (P : OffLadderPath S u v) {j : ℕ}
    (h₀ : 0 < j) (hL : j < P.walk.length) : P.walk.getVert j ∈ walkInterior P.walk :=
  ⟨P.walk.getVert_mem_support j,
    fun h => h₀.ne' ((P.isPath.getVert_eq_start_iff hL.le).mp h),
    fun h => hL.ne ((P.isPath.getVert_eq_end_iff hL.le).mp h)⟩

private theorem path_interior_subset_exterior {u v : V} (P : OffLadderPath S u v) :
    walkInterior P.walk ⊆ S.carrier.vertsᶜ :=
  fun x ⟨hx, hu, hv⟩ => P.internal_off x hx hu hv

theorem path_interior_component {u v : V} (P : OffLadderPath S u v)
    (hlen : 1 < P.walk.length) :
    ∃ C : LadderComponent S, walkInterior P.walk ⊆ componentVerts C ∧
      u ∈ componentAttachments S C ∧ v ∈ componentAttachments S C := by
  let I := walkInterior P.walk
  have hne : I.Nonempty := ⟨P.walk.getVert 1, path_interior_at P (by omega) hlen⟩
  let H := G.induce I
  let f : H →g delete G S.carrier.verts :=
    ⟨fun x => ⟨x.val, path_interior_subset_exterior P x.property⟩, fun h => h⟩
  obtain ⟨x, hx⟩ := hne
  let C := (delete G S.carrier.verts).connectedComponentMk (f ⟨x, hx⟩)
  have hI : I ⊆ componentVerts C := by
    intro y hy
    have hconn := walk_interior_connected P.walk P.isPath P.nontrivial ⟨x, hx⟩
    exact ⟨f ⟨y, hy⟩, ConnectedComponent.sound ((hconn.preconnected ⟨y, hy⟩ ⟨x, hx⟩).map f), rfl⟩
  refine ⟨C, hI, ?_, ?_⟩
  · refine ⟨P.start_mem, P.walk.getVert 1, hI (path_interior_at P (by omega) hlen), ?_⟩
    have ha := P.walk.adj_getVert_succ (i := 0) (by omega)
    rwa [Walk.getVert_zero] at ha
  · let j := P.walk.length - 1
    have hj : j < P.walk.length := by dsimp [j]; omega
    have he : j + 1 = P.walk.length := by dsimp [j]; omega
    refine ⟨P.end_mem, P.walk.getVert j, hI (path_interior_at P (by dsimp [j]; omega) hj), ?_⟩
    have ha := (P.walk.adj_getVert_succ hj).symm
    rwa [he, Walk.getVert_length] at ha

private theorem same_segment_path_long {a c : V} (P : OffLadderPath S a c) (e : LadderEdge)
    (ha : a ∈ segmentVerts S e) (hc : c ∈ segmentVerts S e)
    (hr : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v}) : 1 < P.walk.length := by
  have hn : 0 < P.walk.length := Nat.pos_of_ne_zero (fun h => P.nontrivial (Walk.length_eq_zero_iff.mp h))
  by_contra! hs
  have he : P.walk.length = 1 := by omega
  have hchord : LadderChord S a c :=
    ⟨P.start_mem, P.end_mem, P.walk.adj_of_length_eq_one he, P.chord_if_short he⟩
  obtain ⟨x, hx, hx'⟩ := hr hchord e
  rw [mem_insert_iff, mem_singleton_iff] at hx
  exact hx' (hx.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hc))

private theorem component_of_same_segment_path {a c : V} (A : FaceAllocation S)
    (F : LadderFace) (P : OffLadderPath S a c) (e : LadderEdge)
    (ha : a ∈ segmentVerts S e) (hc : c ∈ segmentVerts S e)
    (hr : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v})
    (hPatch : walkInterior P.walk ⊆ A.patchVerts F) :
    ∃ C : LadderComponent S, A.componentFace C = F ∧
      walkInterior P.walk ⊆ componentVerts C ∧ (walkInterior P.walk).Nonempty ∧
      a ∈ componentAttachments S C ∧ c ∈ componentAttachments S C := by
  have hlen := same_segment_path_long P e ha hc (fun _ _ h => hr h)
  obtain ⟨C, hPC, hca, hcc⟩ := path_interior_component P hlen
  have hP : P.walk.getVert 1 ∈ walkInterior P.walk := path_interior_at P (by omega) hlen
  have h'C := (hPatch hP).resolve_left fun hf =>
    path_interior_subset_exterior P hP (F.boundary_subset S hf)
  obtain ⟨C', hF, hC'⟩ := h'C
  exact ⟨C, (component_eq_of_mem (hPC hP) hC').symm ▸ hF, hPC, ⟨_, hP⟩, hca, hcc⟩

private theorem connector_to_attachment {C : LadderComponent S} {A : Set V} {b : V}
    (hA : A.Nonempty) (hAC : A ⊆ componentVerts C) (hb : b ∈ componentAttachments S C) :
    ∃ a ∈ A, ∃ R : G.Walk a b, R.IsPath ∧
      (∀ x ∈ R.support, x ≠ b → x ∈ componentVerts C) ∧
      ∀ x ∈ R.support, x ≠ a → x ∉ A := by
  obtain ⟨hbS, y, hy, hby⟩ := hb
  obtain ⟨a, ha, y', hy', p, hp, hD, havoid, _⟩ := core_connector (componentVerts_connected C)
    hA (singleton_nonempty y) hAC (singleton_subset_iff.mpr hy)
  have he : y' = y := hy'
  subst y'
  let R := p.concat hby.symm
  have hout : b ∉ p.support := fun h => componentVerts_outside C (hD b h) hbS
  refine ⟨a, ha, R, hp.concat hout _, ?_, ?_⟩
  · intro x hx hxb
    change x ∈ (p.concat hby.symm).support at hx
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    exact hD x (hx.resolve_right hxb)
  · intro x hx hxa hxA
    change x ∈ (p.concat hby.symm).support at hx
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact havoid x hx hxa hxA
    · exact componentVerts_outside C (hAC hxA) hbS

/-- The joining path of a same-segment tripod. Its second contact may
be the off-segment foot of the second crossing path. -/
structure SameSegmentTripodLink {a b c d : V} (P : OffLadderPath S a c) (Q : OffLadderPath S b d) where
  start : V
  finish : V
  on_first : start ∈ walkInterior P.walk
  on_second : finish ∈ walkInterior Q.walk ∨ finish = d
  walk : G.Walk start finish
  isPath : walk.IsPath
  nontrivial : ¬ walk.Nil
  avoids_carrier : ∀ x ∈ walk.support, x ≠ finish → x ∉ S.carrier.verts
  first_contact : ∀ x ∈ walk.support, x ∈ P.walk.support → x = start
  second_contact : ∀ x ∈ walk.support, x ∈ Q.walk.support → x = finish

/-- When all four feet lie on the same segment, a rigid component
provides a path from one crossing path to a face vertex off that
segment. The path is otherwise disjoint from both crossing paths. -/
theorem sameSegment_four_feet_escape {a b c d : V}
    (A : FaceAllocation S) (F : LadderFace) (P : OffLadderPath S a c) (Q : OffLadderPath S b d)
    (e : LadderEdge) (ha : a ∈ segmentVerts S e) (hb : b ∈ segmentVerts S e)
    (hc : c ∈ segmentVerts S e) (hd : d ∈ segmentVerts S e)
    (hr : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hchord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v})
    (hPatch : walkInterior P.walk ⊆ A.patchVerts F) :
    ∃ z ∈ F.boundary S, z ∉ segmentVerts S e ∧
      ∃ x ∈ walkInterior P.walk ∪ walkInterior Q.walk, ∃ R : G.Walk x z, R.IsPath ∧
        (∀ y ∈ R.support, y ≠ z → y ∉ S.carrier.verts) ∧
        {y | y ∈ R.support} ⊆ A.patchVerts F ∧
        ∀ y ∈ R.support, y ∈ P.walk.support ∨ y ∈ Q.walk.support → y = x := by
  classical
  obtain ⟨C, hF, hPC, hP, _, _⟩ := component_of_same_segment_path A F P e ha hc
    (fun _ _ h => hchord h) hPatch
  obtain ⟨z, hz, hzE⟩ := hr C e
  let I := (walkInterior P.walk ∪ walkInterior Q.walk) ∩ componentVerts C
  have hI : I.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨x, Or.inl hx, hPC hx⟩
  obtain ⟨x, hx, R, hR, hRC, havoid⟩ := connector_to_attachment hI
    (show I ⊆ componentVerts C from inter_subset_right) hz
  have hzF : z ∈ F.boundary S := hF ▸ A.component_feet C hz
  refine ⟨z, hzF, hzE, x, hx.1, R, hR,
    fun y hy hyz => componentVerts_outside C (hRC y hy hyz), ?_, ?_⟩
  · intro y hy
    by_cases h : y = z
    · exact Or.inl (h.symm ▸ hzF)
    · exact Or.inr ⟨C, hF, hRC y hy h⟩
  intro y hy hcross
  by_contra hyx
  have hyz : y ≠ z := by
    intro he
    subst y
    have near {u v : V} (T : OffLadderPath S u v)
        (hu : u ∈ segmentVerts S e) (hv : v ∈ segmentVerts S e)
        (hm : z ∈ T.walk.support) : False :=
      T.internal_off z hm (fun h => hzE (h.symm ▸ hu)) (fun h => hzE (h.symm ▸ hv)) hz.1
    exact hcross.elim (near P ha hc) (near Q hb hd)
  have hyC := hRC y hy hyz
  have hyS := componentVerts_outside C hyC
  apply havoid y hy hyx
  refine ⟨?_, hyC⟩
  rcases hcross with hyP | hyQ
  · exact Or.inl ⟨hyP, fun h => hyS (h.symm ▸ P.start_mem), fun h => hyS (h.symm ▸ P.end_mem)⟩
  · exact Or.inr ⟨hyQ, fun h => hyS (h.symm ▸ Q.start_mem), fun h => hyS (h.symm ▸ Q.end_mem)⟩

/-- The bridge alternative for three consecutive feet on one segment
and the fourth outside it. A common component gives the tripod
connector. If the second path uses a different component or is a
chord, escape from the first path to the allocated face instead. -/
theorem sameSegment_three_feet_transition {a b c d : V}
    (A : FaceAllocation S) (F : LadderFace) (P : OffLadderPath S a c) (Q : OffLadderPath S b d)
    (e : LadderEdge) (ha : a ∈ segmentVerts S e) (hb : b ∈ segmentVerts S e)
    (hc : c ∈ segmentVerts S e)
    (hdisjoint : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hr : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hchord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S {u, v})
    (hPatch : walkInterior P.walk ⊆ A.patchVerts F) :
    Nonempty (SameSegmentTripodLink P Q) ∨
      ∃ z ∈ F.boundary S, z ∉ segmentVerts S e ∧ z ≠ d ∧
        ∃ x ∈ walkInterior P.walk, ∃ R : G.Walk x z, R.IsPath ∧
          (∀ y ∈ R.support, y ≠ z → y ∉ S.carrier.verts) ∧
          {y | y ∈ R.support} ⊆ A.patchVerts F ∧
          (∀ y ∈ R.support, y ∈ P.walk.support → y = x) ∧
          Disjoint {y | y ∈ R.support} {y | y ∈ Q.walk.support} ∧
          ∃ C : LadderComponent S, A.componentFace C = F ∧
            (walkInterior P.walk ⊆ componentVerts C) ∧
            a ∈ componentAttachments S C ∧ c ∈ componentAttachments S C ∧
            z ∈ componentAttachments S C ∧
            (∀ y ∈ R.support, y ≠ z → y ∈ componentVerts C) ∧
            Disjoint (componentVerts C) {y | y ∈ Q.walk.support} := by
  classical
  obtain ⟨C, hF, hPC, hP, hca, hcc⟩ := component_of_same_segment_path A F P e ha hc
    (fun _ _ h => hchord h) hPatch
  let J := walkInterior Q.walk ∩ componentVerts C
  by_cases hJ : J.Nonempty
  · obtain ⟨x, hx, y, hy, R, hR, hRC, hI, hJ'⟩ := core_connector (componentVerts_connected C)
      hP hJ hPC (show J ⊆ componentVerts C from inter_subset_right)
    have hn : ¬ R.Nil := fun h => Set.disjoint_left.mp hdisjoint hx.1 (h.eq.symm ▸ hy.1.1)
    refine Or.inl ⟨⟨x, y, hx, Or.inl hy.1, R, hR, hn,
      fun w hw _ => componentVerts_outside C (hRC w hw), ?_, ?_⟩⟩
    · intro w hw hwP
      by_contra hne
      have hwS := componentVerts_outside C (hRC w hw)
      exact hI w hw hne ⟨hwP, fun h => hwS (h.symm ▸ P.start_mem),
        fun h => hwS (h.symm ▸ P.end_mem)⟩
    · intro w hw hwQ
      by_contra hne
      have hwC := hRC w hw
      have hwS := componentVerts_outside C hwC
      exact hJ' w hw hne ⟨⟨hwQ, fun h => hwS (h.symm ▸ Q.start_mem),
        fun h => hwS (h.symm ▸ Q.end_mem)⟩, hwC⟩
  · obtain ⟨z, hz, hzE⟩ := hr C e
    obtain ⟨x, hx, R, hR, hRC, hI⟩ := connector_to_attachment hP hPC hz
    have hP' (w : V) (hw : w ∈ R.support) (hwP : w ∈ P.walk.support) : w = x := by
      by_contra hne
      have hwz : w ≠ z := by
        intro he
        subst w
        exact P.internal_off z hwP (fun h => hzE (h.symm ▸ ha))
          (fun h => hzE (h.symm ▸ hc)) hz.1
      have hwS := componentVerts_outside C (hRC w hw hwz)
      exact hI w hw hne ⟨hwP, fun h => hwS (h.symm ▸ P.start_mem),
        fun h => hwS (h.symm ▸ P.end_mem)⟩
    have hQ' (w : V) (hw : w ∈ R.support) (hwQ : w ∈ Q.walk.support) : w = z := by
      by_contra hne
      have hwC := hRC w hw hne
      have hwS := componentVerts_outside C hwC
      exact hJ ⟨w, ⟨hwQ, fun h => hwS (h.symm ▸ Q.start_mem),
        fun h => hwS (h.symm ▸ Q.end_mem)⟩, hwC⟩
    have hOff (w : V) (hw : w ∈ R.support) (hwz : w ≠ z) : w ∉ S.carrier.verts :=
      componentVerts_outside C (hRC w hw hwz)
    by_cases he : z = d
    · subst z
      have hn : ¬ R.Nil := fun h => path_interior_subset_exterior P hx (h.eq.symm ▸ Q.end_mem)
      exact Or.inl ⟨⟨x, d, hx, Or.inr rfl, R, hR, hn, hOff, hP', hQ'⟩⟩
    · have hdj : Disjoint {y | y ∈ R.support} {y | y ∈ Q.walk.support} := by
        apply Set.disjoint_left.mpr
        intro w hw hwQ
        have hwz := hQ' w hw hwQ
        exact Q.internal_off z (hwz ▸ hwQ) (fun h => hzE (h.symm ▸ hb)) he hz.1
      have hzF : z ∈ F.boundary S := hF ▸ A.component_feet C hz
      have hRpatch : {y | y ∈ R.support} ⊆ A.patchVerts F := by
        intro y hy
        by_cases h : y = z
        · exact Or.inl (h.symm ▸ hzF)
        · exact Or.inr ⟨C, hF, hRC y hy h⟩
      have hCQ : Disjoint (componentVerts C) {y | y ∈ Q.walk.support} := by
        apply Set.disjoint_left.mpr
        intro w hwC hwQ
        have hwS := componentVerts_outside C hwC
        exact hJ ⟨w, ⟨hwQ, fun h => hwS (h.symm ▸ Q.start_mem),
          fun h => hwS (h.symm ▸ Q.end_mem)⟩, hwC⟩
      exact Or.inr ⟨z, hzF, hzE, he, x, hx, R, hR, hOff, hRpatch, hP', hdj,
        C, hF, hPC, hca, hcc, hz, hRC, hCQ⟩

end Paper2.ExtNT2016
