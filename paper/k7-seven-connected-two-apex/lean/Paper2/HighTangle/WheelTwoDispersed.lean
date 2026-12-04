module

public import Paper2.HighTangle.WheelCopiesPlanting
public import Paper2.HighTangle.WheelInnerPlanting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface

attribute [local instance] wheelCopyOrder

variable {n a₁ u₁ b h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

set_option maxHeartbeats 800000 in
/-- The clean planted copy forces planarity upon deleting its two apices. -/
theorem SphericalCut.planar_of_planted_wheel_copies (cut : SphericalCut T A₀ a₁ u₁ b h)
    (yu : Yu2003_2_4) (hfree : ¬ HasK7Minor G) (hG : IsSevenConnected G)
    (apex : Fin 2 ↪ Fin n) (hMajor : range apex = cut.major)
    (S : TemplateSubdivision (wheelCopies (b + 1)) cut.coreGraph)
    (hRoot : ∀ i j a, G.Adj (apex a) (S.vertex (i, wheelCentreInclusion (wheelForkLeaf j a))).val) :
    IsPlanar (delete G (range apex)) := by
  classical
  let Q := cut.coreGraph
  let D := cut.coreDrawing
  let J := delete G (range apex)
  have hMajorDisj : Disjoint (range apex) cut.coreVertices := by
    rw [hMajor]
    exact cut.disjoint.mono (cut.major_original.trans cut.original_apices) cut.core_subset
  let f : cut.coreVertices ↪ ↥(range apex)ᶜ := ⟨fun u => ⟨u.val,
    fun hx => Set.disjoint_left.1 hMajorDisj hx u.2⟩, by
      intro u v he
      have hh := congrArg (Subtype.val : ↥(range apex)ᶜ → Fin n) he
      exact Subtype.ext hh⟩
  let incl : Q →g J := ⟨f, fun e => cut.core_literal e⟩
  let host : Q →g G := ⟨Subtype.val, fun e => cut.core_literal e⟩
  obtain ⟨i, E, hClean⟩ := some_clean_wheel_copy S D cut.designated cut.designated_faces cut.designated_bound
  let Δ := (E 5).disc
  let Wexit : (wheelCopies (b + 1)).Walk (i, wheelSpine) (i, wheelSpine) := .nil
  have hExit : Δᶜ.Nonempty := by
    have hW : walkVertices Wexit ⊆ wheelOutside i (wheelMiddle 5) := by
      intro v hv
      have he : v = (i, wheelSpine) := List.mem_singleton.1 hv
      subst v
      exact Or.inr (by change 6 < 8; decide)
    exact ⟨_, fun hz => Set.disjoint_left.1 (E 5).exterior_disjoint hz
      ((E 5).outside Wexit hW (S.drawnWalk_mem_of_mem_support D Wexit Wexit.start_mem_support))⟩
  let : Nonempty cut.coreVertices := cut.connected.nonempty
  obtain ⟨L⟩ := literal_plane_disc D f (E 5).isClosedDisc hExit
  let P (j : Fin 6) := WheelEnclosure.planeRing E f L j
  let R (j : Fin 6) := (P j).support.dropLast
  let C (j : Fin 6) := L.drawing.cycleImage (R j)
  have hP (j : Fin 6) : (P j).IsCycle := WheelEnclosure.planeRing_isCycle E L j
  have hR (j : Fin 6) : ∀ v ∈ R j, v ∈ L.vertices :=
    fun _ hv => WheelEnclosure.planeRing_vertices E L j (List.mem_of_mem_dropLast hv)
  have hDom (j : Fin 6) : discBd (L.chart ⁻¹' (E j).disc) = C j ∧
      closedInner (C j) = L.chart ⁻¹' (E j).disc ∧ Surface.inner (C j) = L.chart ⁻¹' interior (E j).disc :=
    WheelEnclosure.planeRing_domains E L j
  obtain ⟨B, hB⟩ := D.walkTrace_boundary_of_cycle (S.liftWalk (wheelCopyRing i 5))
    (S.liftWalk_isCycle (wheelCopyRing_isCycle i 5))
  have hF : frontier Δ = ⋃ e ∈ B, closure (D.edge e).val := (E 5).frontier_eq.trans hB
  have hSub : L.graph ≤ J := by
    intro x y e
    obtain ⟨u, v, e', rfl, rfl, _⟩ := (L.edge_eq _ _).1 e
    exact cut.core_literal e'
  have hEdge {x y : ↥(range apex)ᶜ} (hx : x ∈ strictCycleVertices L.drawing (R 5)) (e : J.Adj x y) :
      y ∈ L.vertices ∧ L.graph.Adj x y := by
    have hx' : x ∈ L.vertices := hx.1
    rw [L.vertices_eq] at hx'
    obtain ⟨u, _, rfl⟩ := hx'
    have hu := (WheelEnclosure.mem_strict_planeRing E L 5 u).1 hx
    obtain ⟨v, e', hv, hV⟩ := cut.disc_portion Δ (E 5).isClosedDisc B hF hClean u hu y.val
      (hMajor ▸ (f u).2) (hMajor ▸ y.2) e
    have heq : f v = y := Subtype.ext hv
    have hPt := (D.incident v ⟨s(u, v), e'⟩).2 (Sym2.mem_mk_right _ _)
    refine ⟨?_, (L.edge_eq _ _).2 ⟨u, v, e', rfl, heq, hV⟩⟩
    rw [L.vertices_eq]
    exact ⟨v, hV hPt, heq⟩
  let mid (j : Fin 4) : Fin 6 := j.succ.castSucc
  have hDisj : Pairwise fun j k : Fin 4 => Disjoint {v | v ∈ R (mid j)} {v | v ∈ R (mid k)} := by
    intro j k h
    have h' : mid j ≠ mid k := fun he => h (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))
    exact (WheelEnclosure.planeRing_disjoint E L h').mono
      (fun _ hx => List.mem_of_mem_dropLast hx) (fun _ hx => List.mem_of_mem_dropLast hx)
  have hIn (j : Fin 4) : closedInner (C 0) ⊆ Surface.inner (C (mid j)) := by
    rw [(hDom 0).2.1, (hDom (mid j)).2.2]
    exact preimage_mono ((E 0).nested (E (mid j)) (by change 0 < j.val + 1; omega))
  have hNest (j : Fin 4) : Surface.inner (C (mid j)) ⊆ Surface.inner (C (mid 3)) := by
    rw [(hDom (mid j)).2.2, (hDom (mid 3)).2.2]
    by_cases hj : j = 3
    · subst j
      exact Subset.rfl
    · have hh : mid j < mid 3 := by have h' := j.isLt; change j.val + 1 < 4; omega
      exact preimage_mono (interior_subset.trans ((E (mid j)).nested (E (mid 3)) hh))
  have hOuter : closedInner (C (mid 3)) ⊆ Surface.inner (C 5) := by
    rw [(hDom (mid 3)).2.1, (hDom 5).2.2]
    exact preimage_mono ((E (mid 3)).nested (E 5) (by decide))
  let centre := S.restrict (wheelCentreHom i) (wheelCentreHom_injective i)
  let F := centre.map host Subtype.val_injective
  have hRoot' (j a) : G.Adj (apex a) (F.vertex (wheelForkLeaf j a)) := hRoot i j a
  let inside := strictCycleVertices L.drawing (R 0)
  have hSite : F.support ⊆ Subtype.val '' inside ∪ range (F.vertex ∘ wheelForkFoot) := by
    intro x hx
    have hh : x ∈ host '' centre.support := by
      rcases hx with ⟨v, rfl⟩ | hx
      · exact ⟨centre.vertex v, Or.inl (mem_range_self v), rfl⟩
      · obtain ⟨e, he⟩ := mem_iUnion.1 hx
        change x ∈ ((centre.path e).map host).support at he
        rw [Walk.support_map] at he
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
        exact ⟨u, Or.inr (mem_iUnion.2 ⟨e, hu⟩), rfl⟩
    obtain ⟨u, hu, rfl⟩ := hh
    rcases wheel_centre_support S D i (E 0) hu with hu | ⟨k, rfl⟩
    · exact Or.inl ⟨f u, (WheelEnclosure.mem_strict_planeRing E L 0 u).2 hu, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
  obtain ⟨hRailOutside, hRailDisj⟩ := wheel_lifted_rails S D i (E 0)
  let rail (k : Fin 4) := S.liftWalk ((wheelRail k).map (wheelCopyEmbedding i).toHom)
  have hRail (k : Fin 4) : ∀ v ∈ ((rail k).map incl).support, v ∈ insideᶜ := by
    intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact fun hi => hRailOutside k u hu ((WheelEnclosure.mem_strict_planeRing E L 0 u).1 hi)
  let rail' (k : Fin 4) := ((rail k).map incl).induce insideᶜ (hRail k)
  let feet (k : Fin 4) : ↥insideᶜ := ⟨f (S.vertex (i, wheelRingIn 1 k)),
    hRail k _ ((rail k).map incl).start_mem_support⟩
  let x : Fin 4 ↪ ↥insideᶜ := ⟨feet, fun j k he => by
    have hh := congrArg Subtype.val he
    apply wheelForkFoot_injective
    apply wheelCentreInclusion.injective
    rw [← wheelCentre_foot_layer, ← wheelCentre_foot_layer]
    exact congrArg Prod.snd (S.vertex.injective (f.injective hh))⟩
  have hx (k : Fin 4) : (x k).val ∈ R 0 := by
    apply WheelEnclosure.planeRing_contains E L 0
    rw [wheelCopyRing_vertices]
    exact ⟨rfl, wheelRing_layer _ _⟩
  have hFeet (k : Fin 4) : (x k).val.val = F.vertex (wheelForkFoot k) := by
    change (S.vertex (i, wheelRingIn 1 k)).val = (S.vertex (i, wheelCentreInclusion (wheelForkFoot k))).val
    rw [wheelCentre_foot_layer]
  let rails (k : Fin 4) : Set ↥insideᶜ := walkVertices (rail' k)
  have hRailsDisj : Pairwise fun j k => Disjoint (rails j) (rails k) := by
    have recover (j : Fin 4) {z : ↥insideᶜ} (hz : z ∈ rails j) :
        ∃ u ∈ (rail j).support, f u = z.val := by
      have hh : z.val ∈ ((rail j).map incl).support := by
        have hMap : ((rail' j).support.map Subtype.val) = ((rail j).map incl).support := by
          change ((rail' j).support.map (SimpleGraph.Embedding.induce (G := J) insideᶜ).toHom) = _
          rw [← Walk.support_map, Walk.map_induce]
          rfl
        rw [← hMap]
        exact List.mem_map.2 ⟨z, hz, rfl⟩
      rw [Walk.support_map] at hh
      exact List.mem_map.1 hh
    intro j k hne
    refine Set.disjoint_left.2 ?_
    intro z hz hw
    obtain ⟨u, hu, he⟩ := recover j hz
    obtain ⟨v, hv, he'⟩ := recover k hw
    exact Set.disjoint_left.1 (hRailDisj hne) hu (f.injective (he'.trans he.symm) ▸ hv)
  have hAtOuter (k : Fin 4) : ∃ v ∈ rails k, v.val ∈ R 5 := by
    refine ⟨_, (rail' k).end_mem_support, ?_⟩
    apply WheelEnclosure.planeRing_contains E L 5
    rw [wheelCopyRing_vertices]
    exact ⟨rfl, wheelRing_layer _ _⟩
  exact planar_of_drawn_wheelFork yu F apex hfree hG hRoot' L.drawing hSub L.disc_isClosedDisc L.drawing_inside
    (R 5) (cycle_list_of_walk (P 5) (hP 5)) (hR 5) (hDom 5).1 hEdge (P 0) (hP 0) (hR 0)
    (fun j => f (S.vertex (i, wheelRingVertex (wheelMiddle (mid j)) 0))) (fun j => P (mid j))
    (fun j => hP (mid j)) (fun j => hR (mid j)) hDisj 3 hIn hNest hOuter x hx hFeet hSite rails
    (fun k => (rail' k).connected_induce_support) hRailsDisj (fun k => (rail' k).start_mem_support) hAtOuter

/-- Theorem 4.2. A uniform respectful-order threshold suffices when both
major apices are dispersed. The `b + 1` copies cover the full designated-face
budget supplied by the spherical cut. -/
theorem two_dispersed_apices (dt : DT2014_27) (yu : Yu2003_2_4) (b : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧
      ∀ {n a₁ u₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
        (cut : SphericalCut T A₀ a₁ u₁ b h), IsSevenConnected G → ¬ HasK7Minor G →
        ∀ {dist : Set SphereSpace → Set SphereSpace → ℕ},
        GM14.HasTangleMetric cut.coreDrawing.drawing cut.respectfulOrder cut.orientation dist →
        ∀ a ∈ cut.major, ∀ c ∈ cut.major, a ≠ c → d ≤ cut.respectfulOrder →
        cut.ApexDispersed cut.coreDrawing.drawing dist d ((b + 1) * 12) a →
        cut.ApexDispersed cut.coreDrawing.drawing dist d ((b + 1) * 12) c → IsTwoApex G := by
  classical
  obtain ⟨d, hd, plant⟩ := plant_wheel_copies dt (b + 1)
  refine ⟨d, hd, ?_⟩
  intro n a₁ u₁ h G T A₀ cut hG hfree dist hMetric a ha c hc hac hOrder hda hdc
  let apex : Fin 2 ↪ Fin n := ⟨![a, c], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hac hij).elim
    · exact (hac hij.symm).elim
    · rfl⟩
  have hCard : (range apex).ncard = 2 := by
    rw [ncard_range_of_injective apex.injective, Nat.card_fin]
  have hSub : range apex ⊆ cut.major := by
    rintro v ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact hc
  have hMajor : range apex = cut.major :=
    eq_of_subset_of_ncard_le hSub (hCard.symm ▸ cut.major_bound)
  let D := cut.coreDrawing
  have hDisp (k : Fin 2) : cut.ApexDispersed D.drawing dist d ((b + 1) * 12) (apex k) := by
    fin_cases k
    · exact hda
    · exact hdc
  choose Y hY hCardY hSep using hDisp
  let Z (k : Fin 2) : Set cut.coreVertices := D.vertex.symm '' Y k
  have hSize (k : Fin 2) : (b + 1) * 12 ≤ (Z k).ncard := by
    rw [show (Z k).ncard = (Y k).ncard from ncard_image_of_injective _ D.vertex.symm.injective]
    exact hCardY k
  have hSep' (k : Fin 2) : Separated (fun u v => dist {D.vertexPoint u} {D.vertexPoint v})
      (2 * d + 1) (Z k) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have hn : u ≠ v := fun he => hne (congrArg D.vertex.symm he)
    simpa only [SurfaceGraphDrawing.vertexPoint, Equiv.apply_symm_apply] using hSep k hu hv hn
  obtain ⟨S, hS⟩ := plant D hMetric hOrder Z hSize hSep'
  have hRoot (i j k) : G.Adj (apex k) (S.vertex (i, wheelCentreInclusion (wheelForkLeaf j k))).val := by
    obtain ⟨v, hv, he⟩ := hS i j k
    obtain ⟨w, hw, hwAdj⟩ := hY k hv
    have hw' : w = D.vertex.symm v := by
      apply D.vertex.injective
      rw [D.vertex.apply_symm_apply]
      exact Subtype.ext hw
    exact (hw'.trans he) ▸ hwAdj.symm
  exact ⟨range apex, hCard.le, cut.planar_of_planted_wheel_copies yu hfree hG apex hMajor S hRoot⟩

end Paper2.HighTangle
