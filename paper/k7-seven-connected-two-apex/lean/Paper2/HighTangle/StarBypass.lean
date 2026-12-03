module

public import Paper2.HighTangle.MarkedCycle
public import Paper2.HighTangle.DiscRouting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- A connection on the exterior side of the star rim from one spoke to
another keeps an exterior connected obstacle off one of the two rim arcs. -/
theorem rim_arc_avoiding_exterior_connection (φ : PlaneEmbedding G univ)
    {u : V} (C : G.Walk u u) (hc : C.IsCycle) (hlist : IsCycleList G C.support.dropLast)
    {i j : ℕ} (hij : i < j) (hj : j < C.length) {K M : Set ℂ}
    (hK : K ⊆ (inner (φ.cycleImage C.support.dropLast))ᶜ)
    (hM : M ⊆ (inner (φ.cycleImage C.support.dropLast))ᶜ)
    (hKc : IsCompact K) (hMc : IsCompact M) (hKn : IsPreconnected K) (hMn : IsPreconnected M)
    (hKM : Disjoint K M) (hiK : φ.pt (C.getVert i) ∈ K) (hjK : φ.pt (C.getVert j) ∈ K) :
    ∃ A : G.Walk (C.getVert i) (C.getVert j), A.IsPath ∧
      walkVertices A ⊆ walkVertices C ∧ Disjoint (φ.pt '' walkVertices A) M := by
  obtain ⟨⟨A, ha, hA⟩, ⟨B, hb, hB⟩⟩ := cycle_arcs C hc hij hj
  have hs {a b : V} {P : G.Walk a b} {S : Set ℕ}
      (hP : walkVertices P = C.getVert '' S) : walkVertices P ⊆ walkVertices C := by
    rw [hP]
    rintro _ ⟨k, _, rfl⟩
    exact C.getVert_mem_support k
  have hArev : walkVertices B.reverse = walkVertices B := by
    ext v
    simp [walkVertices]
  by_cases hclear : Disjoint (φ.pt '' cycleInterval C i j) M
  · exact ⟨A, ha, hs hA, hA.symm ▸ hclear⟩
  refine ⟨B.reverse, hb.reverse, hArev.symm ▸ hs hB, ?_⟩
  rw [hArev, hB]
  by_contra hother
  obtain ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, hkM⟩ := Set.not_disjoint_iff_nonempty_inter.1 hclear
  obtain ⟨_, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, hlM⟩ := Set.not_disjoint_iff_nonempty_inter.1 hother
  have hik : i < k := lt_of_le_of_ne hk.1 (fun he => Set.disjoint_left.1 hKM hiK (he.symm ▸ hkM))
  have hkj : k < j := lt_of_le_of_ne hk.2 (fun he => Set.disjoint_left.1 hKM hjK (he ▸ hkM))
  have hlen : C.support.dropLast.length = C.length := by simp
  have hidx {a : ℕ} (ha : a < C.support.dropLast.length) : C.support.dropLast[a] = C.getVert a := by
    rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
  have hJordan := φ.isOArc_cycleImage hlist (fun _ _ => mem_univ _)
  rcases hl.2 with hli | hjl
  · have hli' : l < i := lt_of_le_of_ne hli (fun h => Set.disjoint_left.1 hKM hiK (h ▸ hlM))
    have hcross := φ.pairsCrossOn_cycleImage hlist (fun _ _ => mem_univ _) hli' hik hkj
      (show j < C.support.dropLast.length by rwa [hlen])
    simp only [hidx] at hcross
    exact Set.not_disjoint_iff_nonempty_inter.2
      (exterior_disc_crossing hJordan hM hK hMc hMn hKn hlM hkM hiK hjK hcross) hKM.symm
  · have hjl' : j < l := lt_of_le_of_ne hjl (fun h => Set.disjoint_left.1 hKM hjK (h.symm ▸ hlM))
    have hcross := φ.pairsCrossOn_cycleImage hlist (fun _ _ => mem_univ _) hik hkj hjl'
      (show l < C.support.dropLast.length by rw [hlen]; exact hl.1)
    simp only [hidx] at hcross
    exact Set.not_disjoint_iff_nonempty_inter.2
      (exterior_disc_crossing hJordan hK hM hKc hKn hMn hiK hjK hkM hlM hcross) hKM

private theorem split_path_contact [DecidableEq V] {a b z v : V} {P : G.Walk a b} (hP : P.IsPath)
    (hz : z ∈ P.support) (hvL : v ∈ (P.takeUntil z hz).support)
    (hvR : v ∈ (P.dropUntil z hz).support) : v = z := by
  by_contra hne
  have hnodup := hP.support_nodup
  rw [← P.take_spec hz, Walk.support_append, List.nodup_append'] at hnodup
  have hvR' : v ∈ (P.dropUntil z hz).support.tail := by
    rw [← Walk.cons_tail_support, List.mem_cons] at hvR
    exact hvR.resolve_left hne
  exact hnodup.2.2 hvL hvR'

private theorem append_vertices {a b c : V} (A : G.Walk a b) (B : G.Walk b c) :
    walkVertices (A.append B) = walkVertices A ∪ walkVertices B :=
  Set.ext fun _ => Walk.mem_support_append_iff _ _

/-- Trim the selected star-rim arc, replace the two outer-arm segments
through the centre, and form a rung that meets the bypass only at its port. -/
theorem splice_star_bypass [Finite V] {x l m r a b : V}
    (L : G.Walk x l) (M : G.Walk x m) (R : G.Walk x r) (A : G.Walk a b)
    (hL : L.IsPath) (hM : M.IsPath) (hR : R.IsPath) (hA : A.IsPath)
    (hLR : Disjoint (walkVertices L \ {x}) (walkVertices R \ {x}))
    (hLM : Disjoint (walkVertices L \ {x}) (walkVertices M \ {x}))
    (hRM : Disjoint (walkVertices R \ {x}) (walkVertices M \ {x}))
    (ha : a ∈ walkVertices L) (hb : b ∈ walkVertices R)
    (hAM : Disjoint (walkVertices A) (walkVertices M)) (hm : m ≠ x) :
    ∃ v : V, ∃ B : G.Walk l r, ∃ P : G.Walk v m,
      B.IsPath ∧ P.IsPath ∧ x ∈ walkInterior P ∧
      walkVertices B ∩ walkVertices P = {v} ∧ Disjoint (walkVertices B) (walkVertices M) ∧
      walkVertices B ⊆ (walkVertices L ∪ walkVertices A) ∪ walkVertices R ∧
      walkVertices P ⊆ walkVertices L ∪ walkVertices M := by
  classical

  obtain ⟨v, hv, w, hw, Q, hQ, hQA, hQoff⟩ := trim_between_vertex_sets A hA ha hb
  let I := L.takeUntil v hv
  let U := (L.dropUntil v hv).reverse
  let W := R.dropUntil w hw
  let B := (U.append Q).append W
  let P := I.reverse.append M
  have hxQ : x ∉ walkVertices Q := fun h => Set.disjoint_left.1 hAM (hQA h) M.start_mem_support
  have hvx : v ≠ x := fun h => hxQ (h ▸ Q.start_mem_support)
  have hwx : w ≠ x := fun h => hxQ (h ▸ Q.end_mem_support)
  have hvw : v ≠ w := fun h => Set.disjoint_left.1 hLR ⟨hv, hvx⟩ ⟨h.symm ▸ hw, hvx⟩
  have hUL : walkVertices U ⊆ walkVertices L := by
    intro z hz
    have h : z ∈ (L.dropUntil v hv).support := by
      simpa only [U, walkVertices, mem_ofPred_eq, Walk.support_reverse, List.mem_reverse] using hz
    exact L.support_dropUntil_subset_support hv h
  have hWR : walkVertices W ⊆ walkVertices R := R.support_dropUntil_subset_support hw
  have hI {z : V} (hz : z ∈ walkVertices I.reverse) : z ∈ I.support := by
    simpa only [walkVertices, mem_ofPred_eq, Walk.support_reverse, List.mem_reverse] using hz
  have hIL : walkVertices I.reverse ⊆ walkVertices L := fun _ hz => L.support_takeUntil_subset_support hv (hI hz)
  have hshare {z : V} (hzU : z ∈ walkVertices U) (hzI : z ∈ I.support) : z = v := by
    apply split_path_contact hL hv hzI
    simpa only [U, walkVertices, mem_ofPred_eq, Walk.support_reverse, List.mem_reverse] using hzU
  have hxU : x ∉ walkVertices U := fun h => hvx (hshare h I.start_mem_support).symm
  have hxW : x ∉ walkVertices W := fun h => hwx
    (split_path_contact hR hw (R.takeUntil w hw).start_mem_support h).symm
  have fromQ {z : V} (hz : z ∈ walkVertices Q) (hc : z ∈ walkVertices L ∪ walkVertices R) :
      z = v ∨ z = w := by
    by_contra hn
    exact Set.disjoint_left.1 hQoff ⟨hz, hn⟩ hc
  have hUW : Disjoint (walkVertices U) (walkVertices W) := by
    refine Set.disjoint_left.2 fun z hu hw => ?_
    exact Set.disjoint_left.1 hLR ⟨hUL hu, fun he => hxU (he ▸ hu)⟩ ⟨hWR hw, fun he => hxW (he ▸ hw)⟩
  have hUQ : (U.append Q).IsPath := by
    apply append_isPath (hL.dropUntil hv).reverse hQ
    intro z hu hq
    apply (fromQ hq (Or.inl (hUL hu))).resolve_right
    intro he
    exact Set.disjoint_left.1 hUW (he ▸ hu) W.start_mem_support
  have hB : B.IsPath := by
    apply append_isPath hUQ (hR.dropUntil hw)
    intro z hu hw'
    have hu' := (Set.ext_iff.1 (append_vertices U Q) z).1 hu
    rcases hu' with hu | hq
    · exact (Set.disjoint_left.1 hUW hu hw').elim
    · apply (fromQ hq (Or.inr (hWR hw'))).resolve_left
      intro he
      exact Set.disjoint_left.1 hUW U.end_mem_support (he ▸ hw')
  have hP : P.IsPath := by
    apply append_isPath (hL.takeUntil hv).reverse hM
    intro z hz hzM
    by_contra hn
    exact Set.disjoint_left.1 hLM ⟨hIL hz, hn⟩ ⟨hzM, hn⟩
  have hBv : walkVertices B = (walkVertices U ∪ walkVertices Q) ∪ walkVertices W := by
    change walkVertices ((U.append Q).append W) = _
    rw [append_vertices, append_vertices]
  have hPv : walkVertices P = walkVertices I.reverse ∪ walkVertices M := append_vertices _ _
  have hBM : Disjoint (walkVertices B) (walkVertices M) := by
    rw [hBv]
    refine Set.disjoint_left.2 ?_
    rintro z ((hu | hq) | hw') hzm
    · have hn : z ≠ x := fun he => hxU (he ▸ hu)
      exact Set.disjoint_left.1 hLM ⟨hUL hu, hn⟩ ⟨hzm, hn⟩
    · exact Set.disjoint_left.1 hAM (hQA hq) hzm
    · have hn : z ≠ x := fun he => hxW (he ▸ hw')
      exact Set.disjoint_left.1 hRM ⟨hWR hw', hn⟩ ⟨hzm, hn⟩
  refine ⟨v, B, P, hB, hP, ⟨hPv.symm ▸ Or.inr M.start_mem_support, ?_⟩, ?_, hBM, ?_, ?_⟩
  · exact fun h => h.elim hvx.symm hm.symm
  · ext z
    constructor
    · intro hz
      have hzi := ((Set.ext_iff.1 hPv z).1 hz.2).resolve_right
        (fun h => Set.disjoint_left.1 hBM hz.1 h)
      rcases (Set.ext_iff.1 hBv z).1 hz.1 with (hu | hq) | hw'
      · exact hshare hu (hI hzi)
      · apply (fromQ hq (Or.inl (hIL hzi))).resolve_right
        intro he
        exact Set.disjoint_left.1 hLR ⟨he ▸ hIL hzi, hwx⟩ ⟨hw, hwx⟩
      · have hn : z ≠ x := fun he => hxW (he ▸ hw')
        exact (Set.disjoint_left.1 hLR ⟨hIL hzi, hn⟩ ⟨hWR hw', hn⟩).elim
    · rintro rfl
      exact ⟨hBv.symm ▸ Or.inl (Or.inl U.end_mem_support), hPv.symm ▸ Or.inl I.reverse.start_mem_support⟩
  · rw [hBv]
    exact union_subset_union (union_subset_union hUL hQA) hWR
  · rw [hPv]
    exact union_subset_union hIL Subset.rfl


/-- Obtain the local bypass using the outer-rim arc that joins the two outer
arms while avoiding the middle arm. The post-spoke paths and this return
arc are drawn outside the star rim. -/
theorem local_bypass_from_exterior_return [Finite V] (φ : PlaneEmbedding G univ)
    {u x l m r q : V} (C : G.Walk u u) (hc : C.IsCycle) (hlist : IsCycleList G C.support.dropLast)
    {i j : ℕ} (hij : i < j) (hj : j < C.length) (hx : x ∉ walkVertices C)
    (L : G.Walk (C.getVert i) l) (M : G.Walk q m) (R : G.Walk (C.getVert j) r)
    (O : G.Walk l r) (hl : G.Adj x (C.getVert i)) (hm : G.Adj x q) (hr : G.Adj x (C.getVert j))
    (hL : (L.cons hl).IsPath) (hM : (M.cons hm).IsPath) (hR : (R.cons hr).IsPath) (hO : O.IsPath)
    (hLR : Disjoint (walkVertices L) (walkVertices R))
    (hLM : Disjoint (walkVertices L) (walkVertices M))
    (hRM : Disjoint (walkVertices R) (walkVertices M))
    (hOM : Disjoint (walkVertices O) (walkVertices M))
    (hLl : 2 ≤ L.support.length) (hMl : 2 ≤ M.support.length)
    (hRl : 2 ≤ R.support.length) (hOl : 2 ≤ O.support.length)
    (hfL : φ.pathImage L.support ⊆ (inner (φ.cycleImage C.support.dropLast))ᶜ)
    (hfM : φ.pathImage M.support ⊆ (inner (φ.cycleImage C.support.dropLast))ᶜ)
    (hfR : φ.pathImage R.support ⊆ (inner (φ.cycleImage C.support.dropLast))ᶜ)
    (hfO : φ.pathImage O.support ⊆ (inner (φ.cycleImage C.support.dropLast))ᶜ) :
    ∃ v : V, ∃ B : G.Walk l r, ∃ P : G.Walk v m,
      B.IsPath ∧ P.IsPath ∧ x ∈ walkInterior P ∧ walkVertices B ∩ walkVertices P = {v} ∧
      Disjoint (walkVertices B) (walkVertices (M.cons hm)) ∧
      walkVertices B ⊆ (walkVertices (L.cons hl) ∪ walkVertices C) ∪ walkVertices (R.cons hr) ∧
      walkVertices P ⊆ walkVertices (L.cons hl) ∪ walkVertices (M.cons hm) := by
  let K := (φ.pathImage L.support ∪ φ.pathImage O.support) ∪ φ.pathImage R.support
  let E := φ.pathImage M.support
  have pL := PlaneEmbedding.isPathList_support hL.of_cons (fun _ _ => mem_univ _)
  have pM := PlaneEmbedding.isPathList_support hM.of_cons (fun _ _ => mem_univ _)
  have pR := PlaneEmbedding.isPathList_support hR.of_cons (fun _ _ => mem_univ _)
  have pO := PlaneEmbedding.isPathList_support hO (fun _ _ => mem_univ _)
  obtain ⟨hLc, hLn⟩ := φ.isCompact_isConnected_pathImage pL hLl
  obtain ⟨hMc, hMn⟩ := φ.isCompact_isConnected_pathImage pM hMl
  obtain ⟨hRc, hRn⟩ := φ.isCompact_isConnected_pathImage pR hRl
  obtain ⟨hOc, hOn⟩ := φ.isCompact_isConnected_pathImage pO hOl
  have hKn : IsConnected K :=
    (hLn.union ⟨φ.pt l, φ.pt_mem_pathImage pL hLl L.end_mem_support,
      φ.pt_mem_pathImage pO hOl O.start_mem_support⟩ hOn).union
      ⟨φ.pt r, Or.inr (φ.pt_mem_pathImage pO hOl O.end_mem_support),
        φ.pt_mem_pathImage pR hRl R.end_mem_support⟩ hRn
  have hKE : Disjoint K E :=
    ((φ.disjoint_pathImage pL pM (fun _ ha hb => Set.disjoint_left.1 hLM ha hb)).union_left
      (φ.disjoint_pathImage pO pM (fun _ ha hb => Set.disjoint_left.1 hOM ha hb))).union_left
      (φ.disjoint_pathImage pR pM (fun _ ha hb => Set.disjoint_left.1 hRM ha hb))
  obtain ⟨A, hA, hsub, hAE⟩ := rim_arc_avoiding_exterior_connection φ C hc hlist hij hj
    (union_subset (union_subset hfL hfO) hfR) hfM ((hLc.union hOc).union hRc) hMc
    hKn.isPreconnected hMn.isPreconnected hKE
    (Or.inl (Or.inl (φ.pt_mem_pathImage pL hLl L.start_mem_support)))
    (Or.inr (φ.pt_mem_pathImage pR hRl R.start_mem_support))
  have tail_subset {a b : V} {P : G.Walk a b} (e : G.Adj x a) :
      walkVertices (P.cons e) \ {x} ⊆ walkVertices P := by
    intro z hz
    exact (List.mem_cons.1 hz.1).resolve_left hz.2
  have hAM : Disjoint (walkVertices A) (walkVertices (M.cons hm)) := by
    refine Set.disjoint_left.2 fun z hz hzm => ?_
    rcases List.mem_cons.1 hzm with he | h
    · exact hx (he ▸ hsub hz)
    · exact Set.disjoint_left.1 hAE ⟨z, hz, rfl⟩ (φ.pt_mem_pathImage pM hMl h)
  have hmx : m ≠ x := fun he => (Walk.cons_isPath_iff hm M).1 hM |>.2 (he ▸ M.end_mem_support)
  obtain ⟨v, B, P, hB, hP, hxp, hBP, hBM, hBsub, hPsub⟩ := splice_star_bypass
    (L.cons hl) (M.cons hm) (R.cons hr) A hL hM hR hA (hLR.mono (tail_subset hl) (tail_subset hr))
    (hLM.mono (tail_subset hl) (tail_subset hm)) (hRM.mono (tail_subset hr) (tail_subset hm))
    (List.mem_cons_of_mem _ L.start_mem_support) (List.mem_cons_of_mem _ R.start_mem_support) hAM hmx
  exact ⟨v, B, P, hB, hP, hxp, hBP, hBM,
    hBsub.trans (union_subset_union (union_subset_union Subset.rfl hsub) Subset.rfl), hPsub⟩


end Paper2.HighTangle
