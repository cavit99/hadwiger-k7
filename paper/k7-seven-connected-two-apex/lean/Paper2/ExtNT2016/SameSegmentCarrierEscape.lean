module

public import Paper2.ExtNT2016.SameSegmentEscape
public import Paper2.ExtNT2016.SameSegmentDisjointEscape
public import Paper2.ExtNT2016.SameSegmentRootEscape
import Paper2.ExtNT2016.AdjacentIntervalOrientation

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

private theorem exterior_closed {Z : Set V} {C : ExteriorComponent G Z} {x y : V}
    (hx : x ∈ componentVerts C) (hy : y ∉ Z) (hxy : G.Adj x y) : y ∈ componentVerts C := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, C.mem_supp_of_adj_mem_supp hx hxy, rfl⟩

private theorem connected_subset_of_neighbour_closed {A D : Set V}
    (hA : (G.induce A).Connected) (hAD : (A ∩ D).Nonempty)
    (hclosed : ∀ x ∈ D, ∀ y ∈ A, G.Adj x y → y ∈ D) : A ⊆ D := by
  obtain ⟨a, ha, hd⟩ := hAD
  intro b hb
  obtain ⟨P⟩ := hA.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have h {u v : ↥A} (p : (G.induce A).Walk u v) :
      u.val ∈ D → v.val ∈ D := by
    induction p with
    | nil => exact id
    | cons he _ ih => exact fun hu => ih (hclosed _ hu _ (by exact Subtype.property _) he)
  exact h P hd

theorem nonconsecutive_segment_nonadjacent (S : LadderSubdivision G) (e : LadderEdge) (rev : Bool)
    {i j : ℕ} (hi : i ≤ (directedPath S (e, rev)).length) (hj : j ≤ (directedPath S (e, rev)).length)
    (hn : i + 1 < j ∨ j + 1 < i) :
    ¬ S.carrier.Adj ((directedPath S (e, rev)).getVert i) ((directedPath S (e, rev)).getVert j) := by
  let P := directedPath S (e, rev)
  intro h
  rw [LadderSubdivision.carrier, Subgraph.iSup_adj] at h
  obtain ⟨f, hf⟩ := h
  have hi' := ((S.path f).mem_verts_toSubgraph).mp hf.fst_mem
  have hj' := ((S.path f).mem_verts_toSubgraph).mp hf.snd_mem
  have hef := segment_eq_of_two_common S (hf.adj_sub.ne)
    (directedPath_getVert_mem_segment S (e, rev) i) (directedPath_getVert_mem_segment S (e, rev) j) hi' hj'
  subst f
  have hEq : P.toSubgraph = (S.path e).toSubgraph := by
    cases rev
    · rfl
    · exact (S.path e).toSubgraph_reverse
  have hP : P.IsPath := by
    cases rev
    · exact S.isPath e
    · exact (S.isPath e).reverse
  obtain ⟨k, hk, hkl⟩ := P.toSubgraph_adj_iff.mp (hEq.symm ▸ hf)
  rcases Sym2.eq_iff.mp hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have ha := hP.getVert_injOn (show k ≤ P.length from hkl.le) hi h₁
    have hb := hP.getVert_injOn (show k + 1 ≤ P.length from hkl) hj h₂
    omega
  · have ha := hP.getVert_injOn (show k ≤ P.length from hkl.le) hj h₁
    have hb := hP.getVert_injOn (show k + 1 ≤ P.length from hkl) hi h₂
    omega

/-- A same-segment escape passes through a connected exterior set
with a contact either on the sheltered exterior or off the segment.
The set is chosen after deleting the ladder and the sheltered region. -/
theorem exists_departure_from_same_segment_component {e : LadderEdge} {X : Set V} {x y : V}
    (hRig : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hChord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S ({u, v} : Set V))
    (hx : x ∈ segmentVerts S e) (hy : y ∈ segmentVerts S e) (hxy : x ≠ y)
    (hNE : ¬ S.carrier.Adj x y)
    (R : G.Walk x y) (hR : R.IsPath)
    (hRO : walkInterior R ⊆ (S.carrier.verts ∪ X)ᶜ) :
    ∃ D : Set V, D ⊆ (S.carrier.verts ∪ X)ᶜ ∧ (G.induce D).Connected ∧
      walkInterior R ⊆ D ∧
      (∃ a ∈ D, G.Adj x a) ∧ (∃ b ∈ D, G.Adj y b) ∧
      ((∃ z ∈ X \ S.carrier.verts, ∃ w ∈ D, G.Adj z w) ∨
        ∃ C : LadderComponent S, D = componentVerts C ∧
          ∃ z ∈ componentAttachments S C, z ∉ segmentVerts S e) := by
  have hxS := segment_subset S e hx
  have hyS := segment_subset S e hy
  have hRn : ¬ R.Nil := fun h => hxy h.eq
  have hLen : 1 < R.length := by
    have hPos := Walk.not_nil_iff_lt_length.mp hRn
    by_contra! h
    have hOne : R.length = 1 := by omega
    obtain ⟨z, hz, he⟩ := hChord ⟨hxS, hyS, R.adj_of_length_eq_one hOne, hNE⟩ e
    exact he (hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy))
  let I := walkInterior R
  have hAt (k : ℕ) (h₀ : 0 < k) (h₁ : k < R.length) : R.getVert k ∈ I :=
    ⟨R.getVert_mem_support k, fun h => h₀.ne' ((hR.getVert_eq_start_iff h₁.le).mp h),
      fun h => h₁.ne ((hR.getVert_eq_end_iff h₁.le).mp h)⟩
  have h₁ : R.snd ∈ I := hAt 1 (by decide) hLen
  have h₂ : R.penultimate ∈ I := hAt _ (by omega) (by omega)
  obtain ⟨C, hC⟩ := connected_in_component hRO (walk_interior_connected R hR hRn ⟨R.snd, h₁⟩)
  let D := componentVerts C
  have hDO : D ⊆ (S.carrier.verts ∪ X)ᶜ := componentVerts_outside C
  have hDConn := componentVerts_connected C
  have hxa : ∃ a ∈ D, G.Adj x a := ⟨R.snd, hC h₁, R.adj_snd hRn⟩
  have hyb : ∃ b ∈ D, G.Adj y b := ⟨R.penultimate, hC h₂, (R.adj_penultimate hRn).symm⟩
  refine ⟨D, hDO, hDConn, hC, hxa, hyb, ?_⟩
  by_cases hTouch : ∃ z ∈ X \ S.carrier.verts, ∃ w ∈ D, G.Adj z w
  · exact Or.inl hTouch
  · obtain ⟨C', hC'⟩ := connected_in_component (show D ⊆ S.carrier.vertsᶜ from
      fun _ h hS => hDO h (Or.inl hS)) hDConn
    have hD' : componentVerts C' ⊆ D := by
      apply connected_subset_of_neighbour_closed (componentVerts_connected C')
        ⟨R.snd, hC' (hC h₁), hC h₁⟩
      intro u hu v hv huv
      have hvS := componentVerts_outside C' hv
      have hvX : v ∉ X := fun h => hTouch ⟨v, ⟨h, hvS⟩, u, hu, huv.symm⟩
      exact exterior_closed hu (fun h => h.elim hvS hvX) huv
    exact Or.inr ⟨C', Set.Subset.antisymm hC' hD', hRig C' e⟩

/-- For a shortest leg and a maximal sheltered interval, an escape
ending on the same segment can be replaced by one ending beyond it. -/
theorem exists_shelter_connector_away_from_segment [Finite V] (hG : IsKConnected 4 G)
    {e : LadderEdge} {rev : Bool} {d : V} (T : SameSegmentTripod S e rev d)
    (hmin : ∀ U : SameSegmentTripod S e rev d, T.leg.length ≤ U.leg.length)
    (hRig : ∀ C : LadderComponent S, RigidFeet S (componentAttachments S C))
    (hChord : ∀ ⦃u v⦄, LadderChord S u v → RigidFeet S ({u, v} : Set V)) :
    ∃ lo hi, ¬ sameSegmentSheltered T lo ∧ ¬ sameSegmentSheltered T hi ∧
      (∀ j, lo < j → j < hi → sameSegmentSheltered T j) ∧
      let p := directedPath S (e, rev)
      let X := sameSegmentShelterRegion T lo hi
      ∃ x ∈ X, x ≠ p.getVert lo ∧ x ≠ p.getVert hi ∧ x ≠ T.link.finish ∧
        ∃ y ∈ S.carrier.verts \ X, y ∉ segmentVerts S e ∧
          ∃ R : G.Walk x y, R.IsPath ∧ walkInterior R ⊆ (X ∪ S.carrier.verts)ᶜ ∧
            ∀ z ∈ R.support, z ∉ T.leg.support := by
  classical
  obtain ⟨lo, hi, _, _, hLen, hLo, hHi, hBlock, x, hx, y, hy, R, hR, hCut, hRInt, hRLeg⟩ :=
    exists_shelter_ladder_connector hG T hmin
  let p := directedPath S (e, rev)
  let X := sameSegmentShelterRegion T lo hi
  let L : Set V := {z | z ∈ T.leg.support}
  have hxLo : x ≠ p.getVert lo := fun h => hCut x R.start_mem_support (Or.inl h)
  have hxHi : x ≠ p.getVert hi := fun h => hCut x R.start_mem_support (Or.inr (Or.inl h))
  have hxL : x ≠ T.link.finish := fun h => hCut x R.start_mem_support (Or.inr (Or.inr h))
  have hInt : walkInterior R ⊆ (X ∪ S.carrier.verts)ᶜ :=
    fun z ⟨hz, hzₓ, hzᵧ⟩ => hRInt z hz hzₓ hzᵧ
  refine ⟨lo, hi, hLo, hHi, hBlock, x, hx.1, hxLo, hxHi, hxL, ?_⟩
  by_cases hyE : y ∈ segmentVerts S e
  · have hxS : x ∈ S.carrier.verts := by
      by_contra hn
      exact shelter_exterior_start_away_from_segment T hLo hHi hx.1 hn hxL hy R hR hInt hRLeg hyE
    obtain ⟨U, hLeg, k, hk, hkx, hk₀, hk₁⟩ :=
      sameSegment_shelter_carrier_location_in_block T hLo hHi hBlock hx.1 hxS hxLo hxHi hxL
    have hUCore : U.shelterCore ⊆ X :=
      fun z hz => Or.inr ⟨U, hLeg, ⟨k, hk₀, hk₁, hk⟩, hz⟩
    have hUL : lo ≤ U.left.val := by
      by_contra! h
      exact hLo ⟨U, hLeg, h, hk₀.trans hk.2⟩
    have hUR : U.right.val ≤ hi := by
      by_contra! h
      exact hHi ⟨U, hLeg, hk.1.trans hk₁, h⟩
    have hLegLen : U.leg.length = T.leg.length := by
      have h := congrArg List.length hLeg
      rw [Walk.length_support, Walk.length_support] at h
      omega
    have hxE : x ∈ segmentVerts S e := hkx ▸ directedPath_getVert_mem_segment S (e, rev) k
    have hyP : y ∈ p.support := by
      cases rev
      · exact hyE
      · change y ∈ (S.path e).reverse.support
        rw [Walk.support_reverse, List.mem_reverse]
        exact hyE
    obtain ⟨j, hjy, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hyP
    have hj : j < lo ∨ hi < j := by
      by_contra! h
      exact hy.2 (Or.inl ⟨j, h.1, h.2, hjy⟩)
    have hNE : ¬ S.carrier.Adj x y := by
      have h := nonconsecutive_segment_nonadjacent S e rev (hk₁.le.trans hLen) hjle
        (show k + 1 < j ∨ j + 1 < k by omega)
      exact hjy ▸ hkx ▸ h
    have hxy : x ≠ y := fun h => hy.2 (h ▸ hx.1)
    let E := X ∪ L
    have hRO : walkInterior R ⊆ (S.carrier.verts ∪ E)ᶜ := by
      intro z hz hs
      rcases hs with hs | hs | hs
      · exact hInt hz (Or.inr hs)
      · exact hInt hz (Or.inl hs)
      · exact hRLeg z hz.1 hs
    obtain ⟨D, hDO, hD, _, hxD, hyD, hDout⟩ :=
      exists_departure_from_same_segment_component (X := E) hRig hChord hxE hyE hxy hNE R hR hRO
    have hOffS : D ⊆ S.carrier.vertsᶜ := fun _ hz h => hDO hz (Or.inl h)
    have hOffX : Disjoint D X :=
      Set.disjoint_left.mpr (fun _ hz h => hDO hz (Or.inr (Or.inl h)))
    have hOffL : Disjoint D {z | z ∈ U.leg.support} := by
      apply Set.disjoint_left.mpr
      intro z hz h
      have hL : z ∈ T.leg.support := hLeg ▸ h
      exact hDO hz (Or.inr (Or.inr hL))
    have hOffU : Disjoint D U.shelterCore := hOffX.mono_right hUCore
    let k' : Fin (p.length + 1) := ⟨k, Nat.lt_succ_of_le (hk₁.le.trans hLen)⟩
    let j' : Fin (p.length + 1) := ⟨j, Nat.lt_succ_of_le hjle⟩
    obtain ⟨Q, hQ, hQlen, hQD⟩ := core_path hD (fun h => hOffS h hxS) (fun h => hOffS h hy.1) hxy hxD hyD
    let W : (G.Walk (p.getVert k'.val) (p.getVert j'.val)) := Q.copy hkx.symm hjy.symm
    have hs : W.support = Q.support := Walk.support_copy _ _ _
    have hW : W.IsPath := (Walk.isPath_def _).mpr (hs.symm ▸ hQ.support_nodup)
    have hwq : W.length = Q.length := Walk.length_copy _ _ _
    have hWLen : 1 < W.length := hwq.symm ▸ hQlen
    have hWD : walkInterior W ⊆ D := fun _ ⟨ha, hb, hc⟩ =>
      hQD ⟨hs ▸ ha, fun he => hb (he.trans hkx.symm), fun he => hc (he.trans hjy.symm)⟩
    let P : OffLadderPath S (p.getVert k'.val) (p.getVert j'.val) :=
      ⟨W, hW, hkx.symm ▸ hxS, hjy.symm ▸ hy.1, fun h => hxy (hkx.symm.trans (h.eq.trans hjy)),
        fun _ ha hb hc => hOffS (hWD ⟨ha, hb, hc⟩), fun h => (hWLen.ne' h).elim⟩
    have hPI : (walkInterior P.walk).Nonempty := ⟨W.getVert 1, W.getVert_mem_support 1,
      fun h => (by decide : (1 : ℕ) ≠ 0) ((hW.getVert_eq_start_iff hWLen.le).mp h),
      fun h => hWLen.ne ((hW.getVert_eq_end_iff hWLen.le).mp h)⟩
    let P' := SameSegmentCyclicCross.reversePath P
    have hP'I : walkInterior P'.walk = walkInterior P.walk := by
      ext z
      change (z ∈ W.reverse.support ∧ z ≠ p.getVert j'.val ∧ z ≠ p.getVert k'.val) ↔
        (z ∈ W.support ∧ z ≠ p.getVert k'.val ∧ z ≠ p.getVert j'.val)
      rw [Walk.support_reverse, List.mem_reverse, and_comm (a := z ≠ p.getVert j'.val)]
    have close (V : SameSegmentTripod S e rev d) (hV : V.leg.support = T.leg.support)
        (hFeet : (V.left = k' ∧ V.right = j') ∨ (V.left = j' ∧ V.right = k')) : False := by
      rcases hFeet with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hj' : hi < j := hj.resolve_left (fun h => by
          have ha' : V.left.val = k := congrArg Fin.val ha
          have hb' : V.right.val = j := congrArg Fin.val hb
          have hv : V.left.val < V.right.val := V.left_lt.trans V.right_lt
          omega)
        exact hHi ⟨V, hV, ha.symm ▸ hk₁, hb.symm ▸ hj'⟩
      · have hj' : j < lo := hj.resolve_right (fun h => by
          have ha' : V.left.val = j := congrArg Fin.val ha
          have hb' : V.right.val = k := congrArg Fin.val hb
          have hv : V.left.val < V.right.val := V.left_lt.trans V.right_lt
          omega)
        exact hLo ⟨V, hV, ha.symm ▸ hj', hb.symm ▸ hk₀⟩
    rcases hDout with ⟨z, hz, w, hw, hzw⟩ | ⟨C, hC, z, hz, hzE⟩
    · have hzD : z ∉ D := fun h => hDO h (Or.inr hz.1)
      have hzAdj : ∃ w ∈ D, G.Adj z w := ⟨w, hw, hzw⟩
      by_cases hzL : z ∈ U.leg.support
      · by_cases hzr : z = U.link.finish
        · have hRoot : ∃ w ∈ D, G.Adj U.link.finish w := hzr ▸ hzAdj
          rcases hj with hj | hj
          · obtain ⟨V, hvl, hvr, hV⟩ := U.reattach_left_of_fixed_leg_core hk
              (show j' < U.left from hj.trans_le hUL) P' D hD hOffS (hP'I.symm ▸ hPI)
              (hP'I.symm ▸ hWD) hRoot hOffU hOffL
            exact (close V (hV.trans hLeg) (Or.inr ⟨hvl, hvr⟩)).elim
          · obtain ⟨V, hvl, hvr, hV⟩ := U.reattach_right_of_fixed_leg_core hk
              (show U.right < j' from hUR.trans_lt hj) P D hD hOffS hPI hWD hRoot hOffU hOffL
            exact (close V (hV.trans hLeg) (Or.inl ⟨hvl, hvr⟩)).elim
        · obtain ⟨Q', hQ', _, hQ'D⟩ :=
            core_path hD (fun h => hOffS h hxS) hzD (fun h => hz.2 (h ▸ hxS)) hxD hzAdj
          let V' : G.Walk (p.getVert k'.val) z := Q'.copy hkx.symm rfl
          have hs' : V'.support = Q'.support := Walk.support_copy _ _ _
          have hV' : V'.IsPath := (Walk.isPath_def _).mpr (hs'.symm ▸ hQ'.support_nodup)
          have hI : walkInterior V' ⊆ D := fun v ⟨ha, hb, hc⟩ =>
            hQ'D ⟨hs' ▸ ha, fun h => hb (h.trans hkx.symm), hc⟩
          obtain ⟨V, hV, _, _⟩ := U.exists_shorter_leg_of_segment_contact hk hzL hzr V' hV'
            (fun _ ha => hOffS (hI ha))
            (fun v hv hvx hvc => by
              by_cases hvz : v = z
              · exact hzr (U.shelterCore_meets_leg (hvz ▸ hvc) hzL)
              · exact Set.disjoint_left.mp hOffU (hI ⟨hv, hvx, hvz⟩) hvc)
            (fun v hv hvz hvl => by
              by_cases hvx : v = p.getVert k'.val
              · exact hRLeg x R.start_mem_support (hLeg ▸ (hvx.trans hkx ▸ hvl))
              · exact Set.disjoint_left.mp hOffL (hI ⟨hv, hvx, hvz⟩) hvl)
          exact (hV.not_ge (hLegLen.symm ▸ hmin V)).elim
      · obtain ⟨Q', hQ', _, hQ'D⟩ :=
          core_path hD hzD (fun h => hOffS h hy.1) (fun h => hz.2 (h.symm ▸ hy.1)) hzAdj hyD
        have hzX : z ∈ X := hz.1.resolve_right (fun h => hzL (hLeg.symm ▸ h))
        exact (shelter_exterior_start_away_from_segment T hLo hHi hzX hz.2
          (fun h => hzL ((h.trans (T.same_leg_start U hLeg).symm).symm ▸ U.leg.start_mem_support))
          hy Q' hQ' (fun _ hv h => hDO (hQ'D hv) (h.elim (fun h => Or.inr (Or.inl h)) Or.inl))
          (fun v hv => by
            by_cases hvz : v = z
            · exact fun h => hzL (hLeg.symm ▸ (hvz ▸ h))
            · by_cases hvy : v = y
              · exact fun h => hRLeg y R.end_mem_support (hvy ▸ h)
              · exact fun h => Set.disjoint_left.mp hOffL (hQ'D ⟨hv, hvz, hvy⟩) (hLeg.symm ▸ h))
          hyE).elim
    · have hzAtt := hz
      obtain ⟨hzS, v, hv, hzv⟩ := hz
      by_cases hzd : z = d
      · have hdC : d ∈ componentAttachments S C := hzd ▸ hzAtt
        have hDC : D ⊆ componentVerts C := hC ▸ subset_rfl
        have hCCore : Disjoint (componentVerts C) U.shelterCore := hC ▸ hOffU
        have hCLeg : Disjoint (componentVerts C) {z | z ∈ U.leg.support} := hC ▸ hOffL
        have closeNil (W' : SameSegmentTripod S e rev d) (hV : W'.leg.Nil)
            (hv : (W'.left = k' ∧ W'.right = j') ∨ (W'.left = j' ∧ W'.right = k')) : False := by
          have h0 : T.leg.length = 0 := Nat.eq_zero_of_le_zero (hV.length_eq_zero ▸ hmin W')
          have hn : T.leg.Nil := Walk.length_eq_zero_iff.mp h0
          have hf {a b : V} {P : G.Walk a b} (h : P.Nil) : P.support = [b] := by
            exact (Walk.nil_iff_support_eq.mp h).trans (congrArg List.singleton h.eq)
          exact close W' ((hf hV).trans (hf hn).symm) hv
        rcases hj with hj | hj
        · obtain ⟨V, hl, hr, hV⟩ := U.reattach_left_of_component_away_from_tripod hk
            (show j' < U.left from hj.trans_le hUL) P' C (hP'I.symm ▸ hPI)
            (hP'I.symm ▸ hWD.trans hDC) hdC hCCore hCLeg
          exact (closeNil V hV (Or.inr ⟨hl, hr⟩)).elim
        · obtain ⟨V, hl, hr, hV⟩ := U.reattach_right_of_component_away_from_tripod hk
            (show U.right < j' from hUR.trans_lt hj) P C hPI (hWD.trans hDC) hdC hCCore hCLeg
          exact (closeNil V hV (Or.inl ⟨hl, hr⟩)).elim
      · have hzX : z ∉ X := by
          rintro (⟨i, _, _, he⟩ | ⟨V, hV, _, h⟩)
          · exact hzE (he ▸ directedPath_getVert_mem_segment S (e, rev) i)
          · have he := V.shelterCore_carrier h hzS
            rcases he with he | he
            · exact hzE he
            · exact hzd (he.trans ((T.same_leg_start V hV).trans (by
                have h : T.link.finish ∈ S.carrier.verts := (he.trans (T.same_leg_start V hV)) ▸ hzS
                exact T.link.on_second.elim
                  (fun ⟨hm, ha, hb⟩ => (T.second.internal_off _ hm ha hb h).elim) id)))
        have hzd' : z ∉ T.leg.support := by
          intro h
          have hQz := T.second.walk.support_dropUntil_subset_support T.link_finish_mem_second h
          exact T.second.internal_off z hQz
            (fun he => hzE (he ▸ directedPath_getVert_mem_segment S (e, rev) T.middle.val)) hzd hzS
        have hvD : v ∈ D := hC.symm ▸ hv
        obtain ⟨Q', hQ', _, hQ'D⟩ := core_path hD (fun h => hOffS h hxS) (fun h => hOffS h hzS)
          (fun h => hzX (h ▸ hx.1)) hxD ⟨v, hvD, hzv⟩
        refine ⟨z, ⟨hzS, hzX⟩, hzE, Q', hQ', ?_, ?_⟩
        · exact fun _ h h' => hDO (hQ'D h) (h'.elim (fun h => Or.inr (Or.inl h)) Or.inl)
        · intro v hv h
          by_cases hvx : v = x
          · exact hRLeg x R.start_mem_support (hvx ▸ h)
          · by_cases hvz : v = z
            · exact hzd' (hvz ▸ h)
            · exact hDO (hQ'D ⟨hv, hvx, hvz⟩) (Or.inr (Or.inr h))
  · exact ⟨y, hy, hyE, R, hR, hInt, hRLeg⟩

end Paper2.ExtNT2016
