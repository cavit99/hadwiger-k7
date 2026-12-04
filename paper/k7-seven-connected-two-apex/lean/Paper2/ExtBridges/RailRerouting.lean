module

public import Paper2.BridgeNormalisation

/-! In KNTW Lemma 2.1, a proper rerouting preserves the vertices off the
rails in stable bridge components. Removing a stable attachment from a
rail adds that vertex to such a component. An optimal reachable linkage
therefore cannot bypass a stable attachment. -/

public section

namespace Paper2.ExtBridges

open Set SimpleGraph RailLinkage

variable {V ι : Type} {G : SimpleGraph V} {left right : ι → V}

private theorem component_on {A : Set V} (C : (G.induce A).ConnectedComponent) :
    ComponentOn G A (Subtype.val '' C.supp) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · let e : C.supp ≃ ↥(Subtype.val '' C.supp) :=
      Equiv.ofBijective (fun u => ⟨u.val.val, u.val, u.property, rfl⟩)
        ⟨by
          intro x y h
          exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(Subtype.val '' C.supp) => z.val) h)),
          fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩
    let iso : (G.induce A).induce C.supp ≃g G.induce (Subtype.val '' C.supp) :=
      ⟨e, fun {_ _} => Iff.rfl⟩
    exact Connected.map iso.toHom iso.surjective C.connected_toSimpleGraph
  · rintro u v ⟨x, hx, rfl⟩ hv hadj
    exact ⟨⟨v, hv⟩, C.mem_supp_of_adj_mem_supp hx hadj, rfl⟩

private theorem exists_component_on {A : Set V} {v : V} (hv : v ∈ A) :
    ∃ C, ComponentOn G A C ∧ v ∈ C := by
  let u : A := ⟨v, hv⟩
  let C := (G.induce A).connectedComponentMk u
  exact ⟨_, component_on C, u, (ConnectedComponent.mem_supp_iff C u).mpr rfl, rfl⟩

private theorem connected_closed {A C : Set V} (hA : (G.induce A).Connected)
    (hAC : (A ∩ C).Nonempty)
    (hclosed : ∀ ⦃u v⦄, u ∈ C → v ∈ A → G.Adj u v → v ∈ C) :
    A ⊆ C := by
  obtain ⟨a, ha, hc⟩ := hAC
  intro b hb
  obtain ⟨p⟩ := hA.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have propagate {u v : A} (p : (G.induce A).Walk u v) : u.val ∈ C → v.val ∈ C := by
    induction p with
    | nil => exact id
    | @cons u v w e p ih => exact fun hu => ih (hclosed hu v.property e)
  exact propagate p hc

private theorem components_eq {A C D : Set V} (hC : ComponentOn G A C)
    (hD : ComponentOn G A D) (hmeet : (C ∩ D).Nonempty) :
    C = D :=
  Subset.antisymm
    (connected_closed hC.connected hmeet (by intro _ _ hu hv e; exact hD.closed hu (hC.subset hv) e))
    (connected_closed hD.connected (inter_comm C D ▸ hmeet)
      (by intro _ _ hu hv e; exact hC.closed hu (hD.subset hv) e))

private def stableInterior (L : RailLinkage G left right) : Set V :=
  {x | ∃ C, ComponentOn G L.verticesᶜ C ∧ x ∈ C ∧
    ∃ i j, i ≠ j ∧ (railNeighbours G C ∩ L.rail i).Nonempty ∧
      (railNeighbours G C ∩ L.rail j).Nonempty}

private theorem attachments_path (L : RailLinkage G left right) (B : L.Bridge)
    {x y : V} (hx : x ∈ B.attachments) (hy : y ∈ B.attachments) (hne : x ≠ y) :
    ∃ P : G.Walk x y, P.IsPath ∧ P.edgeSet ⊆ B.edges ∧ walkVertices P ⊆ B.vertices ∧
      ∀ v ∈ walkVertices P, v ≠ x → v ≠ y → v ∉ L.vertices := by
  classical
  cases B with
  | edge a b h _ _ _ =>
      have hx' : x = a ∨ x = b := hx
      have hy' : y = a ∨ y = b := hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (hne rfl).elim
      · refine ⟨h.toWalk, by simp [Walk.isPath_def, h.ne], ?_, ?_, ?_⟩
        · simp [Bridge.edges, Walk.edgeSet, Adj.toWalk]
        · intro v hv
          simpa [Bridge.vertices, walkVertices, Adj.toWalk] using hv
        · simp [walkVertices, Adj.toWalk]
      · refine ⟨h.symm.toWalk, by simp [Walk.isPath_def, h.ne.symm], ?_, ?_, ?_⟩
        · simp [Bridge.edges, Walk.edgeSet, Adj.toWalk, Sym2.eq_swap]
        · intro v hv
          simpa [Bridge.vertices, walkVertices, Adj.toWalk, or_comm] using hv
        · simp [walkVertices, Adj.toWalk]
      · exact (hne rfl).elim
  | component C hC =>
      have hx' : x ∈ railNeighbours G C ∩ L.vertices := hx
      have hy' : y ∈ railNeighbours G C ∩ L.vertices := hy
      obtain ⟨⟨a, ha, hax⟩, _⟩ := hx'
      obtain ⟨⟨b, hb, hby⟩, _⟩ := hy'
      obtain ⟨p⟩ := hC.connected.preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let q : G.Walk a b := p.map (SimpleGraph.Embedding.induce C).toHom
      have hqV : ∀ v ∈ q.support, v ∈ C := by
        intro v hv
        change v ∈ (p.map _).support at hv
        rw [Walk.support_map] at hv
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
        exact w.property
      let P := (hax.symm.toWalk.append q).append hby.toWalk
      have hPV : walkVertices P ⊆ insert x (insert y C) := by
        intro v hv
        change v ∈ ((hax.symm.toWalk.append q).append hby.toWalk).support at hv
        rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hv
        simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with ((rfl | rfl) | hv) | rfl | rfl
        · exact mem_insert _ _
        · exact Or.inr (Or.inr ha)
        · exact Or.inr (Or.inr (hqV v hv))
        · exact Or.inr (Or.inr hb)
        · exact Or.inr (mem_insert _ _)
      have hPE : P.edgeSet ⊆ (Bridge.component C hC : L.Bridge).edges := by
        intro e he
        refine ⟨P.edges_subset_edgeSet (Walk.mem_edgeSet.mp he), ?_⟩
        rw [Walk.mem_edgeSet] at he
        change e ∈ ((hax.symm.toWalk.append q).append hby.toWalk).edges at he
        rw [Walk.edges_append, Walk.edges_append] at he
        simp only [List.mem_append, Adj.toWalk, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | he) | rfl
        · exact ⟨a, ha, by simp⟩
        · obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
          exact ⟨u, hqV u (q.fst_mem_support_of_mem_edges he), by simp⟩
        · exact ⟨b, hb, by simp⟩
      refine ⟨P.toPath, P.toPath.property, ?_, ?_, ?_⟩
      · intro e he
        exact hPE (Walk.mem_edgeSet.mpr (P.edges_toPath_subset_edges (Walk.mem_edgeSet.mp he)))
      · intro v hv
        rcases hPV (P.support_toPath_subset_support hv) with rfl | rfl | hv'
        · exact Or.inr hx
        · exact Or.inr hy
        · exact Or.inl hv'
      · intro v hv hvx hvy
        exact hC.subset ((hPV (P.support_toPath_subset_support hv)).resolve_left hvx |>.resolve_left hvy)

private theorem mem_take {x u v : V} (p : G.Walk u v) (a : ℕ) (ha : a ≤ p.length) :
    x ∈ (p.take a).support ↔ ∃ s ≤ a, p.getVert s = x := by
  constructor
  · intro hx
    obtain ⟨s, hs, hs'⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [Walk.take_length, min_eq_left ha] at hs'
    exact ⟨s, hs', by simpa [Walk.take_getVert, min_eq_right hs'] using hs⟩
  · rintro ⟨s, hs, rfl⟩
    simpa [Walk.take_getVert, min_eq_right hs] using (p.take a).getVert_mem_support s

private theorem mem_drop {x u v : V} (p : G.Walk u v) (b : ℕ) (hb : b ≤ p.length) :
    x ∈ (p.drop b).support ↔ ∃ s, b ≤ s ∧ s ≤ p.length ∧ p.getVert s = x := by
  constructor
  · intro hx
    obtain ⟨s, hs, hs'⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [Walk.drop_length] at hs'
    exact ⟨b + s, by omega, by omega, by simpa [Walk.drop_getVert] using hs⟩
  · rintro ⟨s, hs, _, rfl⟩
    simpa [Walk.drop_getVert, Nat.add_sub_of_le hs] using (p.drop b).getVert_mem_support (s - b)

private theorem splice (L : RailLinkage G left right) (i : ι) (a b : ℕ)
    (hb : b ≤ (L.path i).length) (hab : a < b) (hlong : 2 ≤ (L.path i).length)
    (B : L.Bridge) (hB : B.attachments ⊆ L.rail i)
    (P : G.Walk ((L.path i).getVert a) ((L.path i).getVert b))
    (hP : P.IsPath) (hE : P.edgeSet ⊆ B.edges) (hV : walkVertices P ⊆ B.vertices)
    (hOff : ∀ v ∈ walkVertices P, v ≠ (L.path i).getVert a → v ≠ (L.path i).getVert b →
      v ∉ L.vertices) :
    ∃ M : RailLinkage G left right, L.ProperReroute M ∧
      (∀ j, j ≠ i → M.path j = L.path j) ∧
      (∀ v, v ∈ M.rail i ↔ v ∈ ((L.path i).take a).support ∨ v ∈ P.support ∨
        v ∈ ((L.path i).drop b).support) := by
  classical
  let p := L.path i
  have hb' : b ≤ p.length := hb
  have ha : a ≤ p.length := by omega
  have hne : p.getVert a ≠ p.getVert b := fun h =>
    (Nat.ne_of_lt hab) ((L.isPath i).getVert_injOn ha hb h)
  let before := p.take a
  let after := p.drop b
  let middle := ((p.drop a).take (b - a)).copy rfl
    (by rw [p.drop_getVert, Nat.add_sub_of_le hab.le])
  have hdecomp : p = (before.append middle).append after := by
    nth_rw 1 [← p.append_take_drop_eq b]
    congr 1
    suffices ∀ (m n : ℕ) (hn : a + m = n), p.take n = before.append
        (((p.drop a).take m).copy rfl (by rw [p.drop_getVert, hn])) by
      exact this (b - a) b (Nat.add_sub_of_le hab.le)
    intro m n hn
    subst n
    rw [p.take_add_eq a m]
    symm
    exact Walk.append_copy_copy before ((p.drop a).take m) rfl rfl (p.drop_getVert a m)
  have noBefore {v : V} (hv : v ∈ before.support) (h : v ∈ P.support) : v = p.getVert a := by
    obtain ⟨s, hs, rfl⟩ := (mem_take p a ha).mp hv
    by_contra hneA
    have hneB : p.getVert s ≠ p.getVert b := fun h' =>
      (show s ≠ b by omega) ((L.isPath i).getVert_injOn (by omega : s ≤ p.length) hb h')
    exact hOff _ h hneA hneB (L.rail_subset i (p.getVert_mem_support s))
  have noAfter {v : V} (hv : v ∈ after.support) (h : v ∈ P.support) : v = p.getVert b := by
    obtain ⟨s, hs, hs', rfl⟩ := (mem_drop p b hb).mp hv
    by_contra hneB
    have hneA : p.getVert s ≠ p.getVert a := fun h' =>
      (show s ≠ a by omega) ((L.isPath i).getVert_injOn hs' ha h')
    exact hOff _ h hneA hneB (L.rail_subset i (p.getVert_mem_support s))
  have oldDisjoint : before.support.Disjoint after.support := by
    intro v hv hv'
    obtain ⟨s, hs, hsv⟩ := (mem_take p a ha).mp hv
    obtain ⟨t, ht, ht', htv⟩ := (mem_drop p b hb).mp hv'
    exact (show s ≠ t by omega)
      ((L.isPath i).getVert_injOn (by omega : s ≤ p.length) ht' (hsv.trans htv.symm))
  let Q := (before.append P).append after
  have start_not_tail {u v : V} {s : G.Walk u v} (hs : s.IsPath) : u ∉ s.support.tail := by
    have hn := hs.support_nodup
    rw [← s.cons_tail_support] at hn
    exact (List.nodup_cons.mp hn).1
  have hQ : Q.IsPath := by
    have pb : (before.append P).IsPath := by
      apply (Walk.isPath_append _ _).mpr
      refine ⟨(L.isPath i).take a, hP.tail, ?_⟩
      intro v hv hv'
      exact start_not_tail hP (noBefore hv (List.mem_of_mem_tail hv') ▸ hv')
    apply (Walk.isPath_append _ _).mpr
    refine ⟨pb, ((L.isPath i).drop b).tail, ?_⟩
    intro v hv hv'
    have hvA := List.mem_of_mem_tail hv'
    rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
    · exact oldDisjoint hv hvA
    · have he := noAfter hvA hv
      exact start_not_tail ((L.isPath i).drop b) (he ▸ hv')
  let paths (j : ι) : G.Walk (left j) (right j) :=
    if h : i = j then h ▸ Q else L.path j
  have hi : paths i = Q := by simp [paths]
  have hj (j : ι) (h : j ≠ i) : paths j = L.path j := by simp [paths, h.symm]
  have hAvoid (j : ι) (h : j ≠ i) : Disjoint (walkVertices Q) (L.rail j) := by
    apply Set.disjoint_left.mpr
    intro v hv hv'
    have hnot : v ∉ L.rail i := fun ht => Set.disjoint_left.mp (L.disjoint h) hv' ht
    rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
    · rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
      · obtain ⟨s, _, rfl⟩ := (mem_take p a ha).mp hv
        exact hnot (p.getVert_mem_support s)
      · exact hOff _ hv
          (fun h => hnot (h ▸ p.getVert_mem_support a))
          (fun h => hnot (h ▸ p.getVert_mem_support b)) (L.rail_subset j hv')
    · obtain ⟨s, _, _, rfl⟩ := (mem_drop p b hb).mp hv
      exact hnot (p.getVert_mem_support s)
  let M : RailLinkage G left right := {
    path := paths
    isPath := fun j => by
      by_cases h : j = i
      · subst j
        rw [hi]
        exact hQ
      · rw [hj j h]
        exact L.isPath j
    advances := L.advances
    disjoint := by
      intro j l hjl
      by_cases hj' : j = i
      · subst j
        rw [hi, hj l hjl.symm]
        exact hAvoid l hjl.symm
      · by_cases hl' : l = i
        · subst l
          rw [hj j hj', hi]
          exact (hAvoid j hj').symm
        · rw [hj j hj', hj l hl']
          exact L.disjoint hjl
  }
  refine ⟨M, ⟨i, p.getVert a, p.getVert b, before, middle, P, after, B,
    hlong, hne, hB, hE, hV, hOff, hdecomp, hi, hj⟩, hj, ?_⟩
  intro v
  change v ∈ (paths i).support ↔ _
  rw [hi, Walk.mem_support_append_iff, Walk.mem_support_append_iff, or_assoc]

private theorem contact_of_meeting_old_rail {L M : RailLinkage G left right} {D : Set V}
    (hD : ComponentOn G M.verticesᶜ D) (j : ι)
    (compat : ∀ ⦃v⦄, v ∈ L.rail j → v ∈ M.vertices → v ∈ M.rail j)
    (meet : (L.rail j ∩ D).Nonempty) : (railNeighbours G D ∩ M.rail j).Nonempty := by
  by_contra h
  have hsub := connected_closed (L.path j).connected_induce_support meet (by
    intro u v hu hv e
    by_cases hv' : v ∈ M.vertices
    · exact (h ⟨v, ⟨u, hu, e⟩, compat hv hv'⟩).elim
    · exact hD.closed hu hv' e)
  exact hD.subset (hsub (L.left_mem j)) (M.rail_subset j (M.left_mem j))

private theorem contact_of_old_contact {L M : RailLinkage G left right} {D : Set V}
    (hD : ComponentOn G M.verticesᶜ D) (j : ι)
    (compat : ∀ ⦃v⦄, v ∈ L.rail j → v ∈ M.vertices → v ∈ M.rail j)
    (old : (railNeighbours G D ∩ L.rail j).Nonempty) :
    (railNeighbours G D ∩ M.rail j).Nonempty := by
  obtain ⟨v, ⟨u, hu, e⟩, hv⟩ := old
  by_cases hv' : v ∈ M.vertices
  · exact ⟨v, ⟨u, hu, e⟩, compat hv hv'⟩
  · exact contact_of_meeting_old_rail hD j compat ⟨v, hv, hD.closed hu hv' e⟩

private theorem stableInterior_mono {L M : RailLinkage G left right} {i : ι}
    (B : L.Bridge) (hB : B.attachments ⊆ L.rail i)
    (new : M.vertices \ L.vertices ⊆ B.vertices)
    (compat : ∀ j ⦃v⦄, v ∈ L.rail j → v ∈ M.vertices → v ∈ M.rail j) :
    stableInterior L ⊆ stableInterior M := by
  rintro x ⟨C, hC, hx, j, l, hjl, hj, hl⟩
  have hdis : Disjoint C B.vertices := by
    refine Set.disjoint_left.mpr fun v hv hvB => ?_
    cases B with
    | edge u w _ hu hw _ =>
      exact hC.subset hv ((show v = u ∨ v = w from hvB).elim (· ▸ hu) (· ▸ hw))
    | component K hK =>
      have hvK : v ∈ K := (show v ∈ K ∨ v ∈ railNeighbours G K ∩ L.vertices from hvB).resolve_right
        (fun h => hC.subset hv h.2)
      have he := components_eq hC hK ⟨v, hv, hvK⟩
      obtain ⟨a, ha, ha'⟩ := hj
      obtain ⟨b, hb, hb'⟩ := hl
      have haI := hB ⟨he ▸ ha, L.rail_subset j ha'⟩
      have hbI := hB ⟨he ▸ hb, L.rail_subset l hb'⟩
      have hj' : j = i := by
        by_contra h
        exact Set.disjoint_left.mp (L.disjoint h) ha' haI
      have hl' : l = i := by
        by_contra h
        exact Set.disjoint_left.mp (L.disjoint h) hb' hbI
      exact hjl (hj'.trans hl'.symm)
  have hCoff : C ⊆ M.verticesᶜ := fun v hv hm =>
    Set.disjoint_left.mp hdis hv (new ⟨hm, hC.subset hv⟩)
  obtain ⟨D, hD, hxD⟩ := exists_component_on (hCoff hx)
  have hCD := connected_closed hC.connected ⟨x, hx, hxD⟩
    (by intro u v hu hv e; exact hD.closed hu (hCoff hv) e)
  have liftContact (q : ι) (h : (railNeighbours G C ∩ L.rail q).Nonempty) :
      (railNeighbours G D ∩ M.rail q).Nonempty := by
    apply contact_of_old_contact hD q (compat q)
    obtain ⟨a, ⟨v, hv, e⟩, ha⟩ := h
    exact ⟨a, ⟨v, hCD hv, e⟩, ha⟩
  exact ⟨D, hD, hxD, j, l, hjl, liftContact j hj, liftContact l hl⟩

private def stableAttachment (L : RailLinkage G left right) (i : ι) (v : V) : Prop :=
  ∃ B : L.Bridge, v ∈ B.attachments ∧ ¬ B.attachments ⊆ L.rail i

private theorem removed_attachment {L M : RailLinkage G left right} {i : ι} {x : V}
    (hi : x ∈ L.rail i) (hx : x ∉ M.vertices) (ha : stableAttachment L i x)
    (B : L.Bridge) (hB : B.attachments ⊆ L.rail i) (new : M.vertices \ L.vertices ⊆ B.vertices)
    (compat : ∀ j ⦃v⦄, v ∈ L.rail j → v ∈ M.vertices → v ∈ M.rail j) :
    x ∈ stableInterior M := by
  obtain ⟨D, hD, hxD⟩ := exists_component_on (G := G) (A := M.verticesᶜ) hx
  have hI := contact_of_meeting_old_rail hD i (compat i) ⟨x, hi, hxD⟩
  obtain ⟨A, hA, hAnot⟩ := ha
  cases A with
  | edge u v adj hu hv unused =>
      have other {y : V} (hy : y ∈ L.vertices) (e : G.Adj x y) (hy' : y ∉ L.rail i) :
          x ∈ stableInterior M := by
        obtain ⟨j, hj⟩ := mem_iUnion.mp hy
        have hne : i ≠ j := fun h => hy' (h.symm ▸ hj)
        have hJ := contact_of_old_contact hD j (compat j) ⟨y, ⟨x, hxD, e⟩, hj⟩
        exact ⟨D, hD, hxD, i, j, hne, hI, hJ⟩
      rcases (show x = u ∨ x = v from hA) with rfl | rfl
      · exact other hv adj (fun hv' => hAnot (fun _ h => h.elim (· ▸ hi) (· ▸ hv')))
      · exact other hu adj.symm (fun hu' => hAnot (fun _ h => h.elim (· ▸ hu') (· ▸ hi)))
  | component C hC =>
      obtain ⟨v, hvB, hv'⟩ := not_subset.mp hAnot
      obtain ⟨⟨w, hw, hwv⟩, hv⟩ := (show v ∈ railNeighbours G C ∩ L.vertices from hvB)
      have hCoff : C ⊆ M.verticesᶜ := by
        intro t ht hm
        have htB := new ⟨hm, hC.subset ht⟩
        cases B with
        | edge a b _ ha hb _ =>
          exact hC.subset ht ((show t = a ∨ t = b from htB).elim (· ▸ ha) (· ▸ hb))
        | component K hK =>
          have htK : t ∈ K :=
            (show t ∈ K ∨ t ∈ railNeighbours G K ∩ L.vertices from htB).resolve_right
              (fun ht' => hC.subset ht ht'.2)
          have he := components_eq hC hK ⟨t, ht, htK⟩
          exact hv' (hB ⟨⟨w, he ▸ hw, hwv⟩, hv⟩)
      obtain ⟨⟨u, hu, e⟩, _⟩ := hA
      have hCD := connected_closed hC.connected ⟨u, hu, hD.closed hxD (hCoff hu) e.symm⟩
        (by intro a b ha hb e; exact hD.closed ha (hCoff hb) e)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hv
      have hJ := contact_of_old_contact hD j (compat j) ⟨v, ⟨w, hCD hw, hwv⟩, hj⟩
      exact ⟨D, hD, hxD, i, j, fun h => hv' (h.symm ▸ hj), hI, hJ⟩

private theorem splice_bridge (L : RailLinkage G left right) (i : ι) (a b : ℕ)
    (hb : b ≤ (L.path i).length) (hab : a + 1 < b)
    (B : L.Bridge) (hB : B.attachments ⊆ L.rail i)
    (haB : (L.path i).getVert a ∈ B.attachments) (hbB : (L.path i).getVert b ∈ B.attachments) :
    ∃ M : RailLinkage G left right, L.ProperReroute M ∧
      M.vertices \ L.vertices ⊆ B.vertices ∧
      stableInterior L ⊆ stableInterior M ∧
      (∀ t, a < t → t < b → (L.path i).getVert t ∉ M.vertices) ∧
      ∀ t, a < t → t < b → stableAttachment L i ((L.path i).getVert t) →
        (L.path i).getVert t ∈ stableInterior M := by
  let p := L.path i
  have hb' : b ≤ p.length := hb
  have hne : p.getVert a ≠ p.getVert b := fun h =>
    (show a ≠ b by omega) ((L.isPath i).getVert_injOn (by omega : a ≤ p.length) hb h)
  obtain ⟨P, hp, hE, hV, hOff⟩ := attachments_path L B haB hbB hne
  obtain ⟨M, hMove, hOther, hRail⟩ := splice L i a b hb (by omega) (by omega) B hB P hp hE hV hOff
  have other (j : ι) (h : j ≠ i) : M.rail j = L.rail j := by
    unfold RailLinkage.rail
    rw [hOther j h]
  have hNew : M.vertices \ L.vertices ⊆ B.vertices := by
    rintro v ⟨hv, hv'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    by_cases h : j = i
    · subst j
      rcases (hRail v).mp hj with ha | hp | hb
      · obtain ⟨t, _, rfl⟩ := (mem_take p a (by omega)).mp ha
        exact (hv' (L.rail_subset i (p.getVert_mem_support t))).elim
      · exact hV hp
      · obtain ⟨t, _, _, rfl⟩ := (mem_drop p b hb').mp hb
        exact (hv' (L.rail_subset i (p.getVert_mem_support t))).elim
    · exact (hv' (L.rail_subset j (other j h ▸ hj))).elim
  have hCompat (j : ι) ⦃v⦄ (hv : v ∈ L.rail j) (hv' : v ∈ M.vertices) : v ∈ M.rail j := by
    by_cases h : j = i
    · subst j
      obtain ⟨l, hl⟩ := mem_iUnion.mp hv'
      by_cases hli : l = i
      · exact hli ▸ hl
      · have hl' : v ∈ L.rail l := other l hli ▸ hl
        exact (Set.disjoint_left.mp (L.disjoint hli) hl' hv).elim
    · exact (other j h).symm ▸ hv
  have hRemoved (t : ℕ) (ht : a < t) (ht' : t < b) : p.getVert t ∉ M.vertices := by
    intro hm
    have hpi := L.isPath i
    have different (s : ℕ) (hs : s ≤ p.length) (hst : t ≠ s) :
        p.getVert t ≠ p.getVert s := fun h => hst (hpi.getVert_injOn (by omega : t ≤ p.length) hs h)
    rcases (hRail (p.getVert t)).mp (hCompat i (p.getVert_mem_support t) hm) with ha | hp | hb
    · obtain ⟨s, hs, he⟩ := (mem_take p a (by omega)).mp ha
      exact different s (by omega) (by omega) he.symm
    · exact hOff _ hp (different a (by omega) (by omega)) (different b hb' (by omega))
        (L.rail_subset i (p.getVert_mem_support t))
    · obtain ⟨s, hs, hs', he⟩ := (mem_drop p b hb').mp hb
      exact different s hs' (by omega) he.symm
  exact ⟨M, hMove, hNew, stableInterior_mono B hB hNew hCompat, hRemoved,
    fun t ht ht' ha => removed_attachment (p.getVert_mem_support t)
      (hRemoved t ht ht') ha B hB hNew hCompat⟩

private noncomputable def measure (L : RailLinkage G left right) : ℕ × ℕ :=
  (Nat.card V - (stableInterior L).ncard, L.vertices.ncard)

private def Optimal (L : RailLinkage G left right) : Prop :=
  ∀ N, L.ProperReroute N → (measure L).1 < (measure N).1 ∨
    ((measure L).1 = (measure N).1 ∧ (measure L).2 ≤ (measure N).2)

private theorem exists_optimal (L : RailLinkage G left right) :
    ∃ M : RailLinkage G left right, Relation.ReflTransGen ProperReroute L M ∧ Optimal M := by
  classical
  let A := fun n => ∃ M, Relation.ReflTransGen ProperReroute L M ∧ (measure M).1 = n
  have hA : ∃ n, A n := ⟨_, L, .refl, rfl⟩
  let B := fun n => ∃ M, Relation.ReflTransGen ProperReroute L M ∧
    (measure M).1 = Nat.find hA ∧ (measure M).2 = n
  have hB : ∃ n, B n := by
    obtain ⟨M, hM, hEq⟩ := Nat.find_spec hA
    exact ⟨_, M, hM, hEq, rfl⟩
  obtain ⟨M, hM, h₁, h₂⟩ := Nat.find_spec hB
  refine ⟨M, hM, fun N hN => ?_⟩
  have hreach := hM.tail hN
  have hle := Nat.find_min' hA (show A (measure N).1 from ⟨N, hreach, rfl⟩)
  rcases lt_or_eq_of_le (h₁.symm ▸ hle : (measure M).1 ≤ (measure N).1) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h₂.trans_le (Nat.find_min' hB
      (show B (measure N).2 from ⟨N, hreach, h.symm.trans h₁, rfl⟩))⟩

private theorem ncard_stableInterior_le [Finite V] (L : RailLinkage G left right) :
    (stableInterior L).ncard ≤ Nat.card V :=
  ncard_univ (α := V) ▸ ncard_le_ncard (subset_univ _)

private theorem no_stable_inside [Finite V] (L : RailLinkage G left right) (optimal : Optimal L)
    (i : ι) (B : L.Bridge) (hB : B.attachments ⊆ L.rail i) {a t b : ℕ}
    (hb : b ≤ (L.path i).length) (hat : a < t) (htb : t < b)
    (haB : (L.path i).getVert a ∈ B.attachments) (hbB : (L.path i).getVert b ∈ B.attachments) :
    ¬ stableAttachment L i ((L.path i).getVert t) := by
  intro h
  obtain ⟨M, hm, _, hsub, _, hpromote⟩ :=
    splice_bridge L i a b hb (by omega) B hB haB hbB
  have ht : (L.path i).getVert t ∉ stableInterior L := by
    rintro ⟨C, hC, ht, _⟩
    exact hC.subset ht (L.rail_subset i ((L.path i).getVert_mem_support t))
  have hlt := ncard_lt_ncard (lt_of_le_not_ge hsub (fun h' => ht (h' (hpromote t hat htb h))))
  have hbound := ncard_stableInterior_le M
  have hopt := optimal M hm
  change Nat.card V - (stableInterior L).ncard < Nat.card V - (stableInterior M).ncard ∨
    (Nat.card V - (stableInterior L).ncard = Nat.card V - (stableInterior M).ncard ∧ _) at hopt
  omega

private theorem rail_edge_positions {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
    (he : s(p.getVert a, p.getVert b) ∈ p.edgeSet) : a + 1 = b ∨ b + 1 = a := by
  obtain ⟨t, ht, heq⟩ := p.mk_mem_edges_iff_exists.mp (Walk.mem_edgeSet.mp he)
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have h₁ := hp.getVert_injOn ht.le ha hu
    have h₂ := hp.getVert_injOn (show t + 1 ≤ p.length by omega) hb hv
    exact Or.inl (by omega)
  · have h₁ := hp.getVert_injOn ht.le hb hu
    have h₂ := hp.getVert_injOn (show t + 1 ≤ p.length by omega) ha hv
    exact Or.inr (by omega)

private theorem no_chord [Finite V] (L : RailLinkage G left right) (optimal : Optimal L)
    (i : ι) (u v : V) (e : G.Adj u v) (hu : u ∈ L.rail i) (hv : v ∈ L.rail i)
    (unused : ∀ j, s(u, v) ∉ (L.path j).edgeSet) : False := by
  let p := L.path i
  obtain ⟨a, ha, ham⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  obtain ⟨b, hb, hbm⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have ordered (a b : ℕ) (ha : a ≤ p.length) (hb : b ≤ p.length) (hab : a < b)
      (adj : G.Adj (p.getVert a) (p.getVert b))
      (hUnused : ∀ j, s(p.getVert a, p.getVert b) ∉ (L.path j).edgeSet) : False := by
    have hgap : a + 1 < b := by
      by_contra! h
      have eq : b = a + 1 := by omega
      apply hUnused i
      apply Walk.mem_edgeSet.mpr
      exact p.mk_mem_edges_iff_exists.mpr ⟨a, by omega, by rw [eq]⟩
    have hs : p.getVert a ∈ L.rail i := p.getVert_mem_support a
    have ht : p.getVert b ∈ L.rail i := p.getVert_mem_support b
    let B : L.Bridge := .edge _ _ adj (L.rail_subset i hs) (L.rail_subset i ht) hUnused
    have hB : B.attachments ⊆ L.rail i := by
      intro x hx
      exact (show x = p.getVert a ∨ x = p.getVert b from hx).elim (· ▸ hs) (· ▸ ht)
    obtain ⟨M, hstep, hNew, hmono, hRemoved, _⟩ :=
      splice_bridge L i a b hb hgap B hB (by left; rfl) (by right; rfl)
    have hML : M.vertices ⊆ L.vertices := fun w hw => by
      by_contra h
      exact h (L.rail_subset i (hB (show w ∈ B.attachments from hNew ⟨hw, h⟩)))
    have hStrict := ncard_lt_ncard (lt_of_le_not_ge hML fun h =>
      hRemoved (a + 1) (by omega) hgap (h (L.rail_subset i (p.getVert_mem_support (a + 1)))))
    have hCount := ncard_le_ncard hmono
    have hOpt := optimal M hstep
    unfold measure at hOpt
    omega
  rcases lt_trichotomy a b with hab | hab | hab
  · refine ordered a b ham hbm hab ?_ ?_
    · rwa [ha, hb]
    · intro j
      change s((L.path i).getVert a, (L.path i).getVert b) ∉ _
      rw [ha, hb]
      exact unused j
  · exact e.ne (ha.symm.trans (hab ▸ hb))
  · refine ordered b a hbm ham hab ?_ ?_
    · rw [hb, ha]
      exact e.symm
    · intro j
      rw [hb, ha, Sym2.eq_swap]
      exact unused j

private theorem component_pocket {A D : Set V} {z : V}
    (hz : z ∈ D) (hDA : D ⊆ A) (closed : ∀ ⦃u v⦄, u ∈ D → v ∈ A → G.Adj u v → v ∈ D) :
    ∃ C, ComponentOn G A C ∧ z ∈ C ∧ C ⊆ D := by
  obtain ⟨C, hC, hCz⟩ := exists_component_on (G := G) (hDA hz)
  refine ⟨C, hC, hCz, connected_closed hC.connected ⟨z, hCz, hz⟩ ?_⟩
  intro u v hu hv e
  exact closed hu (hC.subset hv) e

private theorem pocket_of_component [Finite V] (L : RailLinkage G left right) (optimal : Optimal L)
    (i : ι) {B : Set V} (hB : ComponentOn G L.verticesᶜ B)
    (hAttach : railNeighbours G B ∩ L.vertices ⊆ L.rail i) :
    ∃ (x y : V) (C : Set V), x ∈ L.rail i ∧ y ∈ L.rail i ∧
      ComponentOn G ({x, y} : Set V)ᶜ C ∧ (C ∩ B).Nonempty ∧
      Disjoint C (L.vertices \ L.rail i) := by
  classical
  let p := L.path i
  let attached := fun t : ℕ => t ≤ p.length ∧ p.getVert t ∈ railNeighbours G B ∩ L.vertices
  obtain ⟨z, hz⟩ := hB.connected.nonempty
  by_cases hA : ∃ t, attached t
  · let lo := Nat.find hA
    let hi := Nat.findGreatest attached p.length
    have hlo : attached lo := Nat.find_spec hA
    have hhi : attached hi := Nat.findGreatest_spec hlo.1 hlo
    have hlow : lo ≤ hi := Nat.find_min' hA hhi
    let marked := fun t => t = 0 ∨ t = p.length ∨ stableAttachment L i (p.getVert t)
    let a := Nat.findGreatest marked lo
    have hex : ∃ t, hi ≤ t ∧ marked t := ⟨p.length, hhi.1, Or.inr (Or.inl rfl)⟩
    let b := Nat.find hex
    have ha : a ≤ lo := Nat.findGreatest_le _
    have ham : marked a := Nat.findGreatest_spec (Nat.zero_le lo) (Or.inl rfl)
    have ⟨hbi, hbm⟩ : hi ≤ b ∧ marked b := Nat.find_spec hex
    have hb : b ≤ p.length := Nat.find_min' hex ⟨hhi.1, Or.inr (Or.inl rfl)⟩
    have noMark {t : ℕ} (hat : a < t) (htb : t < b) : ¬ marked t := by
      intro hm
      by_cases ht : t ≤ lo
      · exact Nat.findGreatest_is_greatest hat ht hm
      by_cases ht' : hi ≤ t
      · exact Nat.find_min hex htb ⟨ht', hm⟩
      have hs : stableAttachment L i (p.getVert t) :=
        (hm.resolve_left (by omega)).resolve_left (by omega)
      exact no_stable_inside L optimal i (.component B hB) hAttach hhi.1
        (by omega : lo < t) (by omega : t < hi) hlo.2 hhi.2 hs
    let interval := p.getVert '' Icc a b
    let interior := p.getVert '' Ioo a b
    let cut : Set V := {p.getVert a, p.getVert b}
    let D := interior ∪ {v | ∃ C, ComponentOn G L.verticesᶜ C ∧ v ∈ C ∧
      railNeighbours G C ∩ L.vertices ⊆ interval}
    have interiorRail : interior ⊆ L.rail i := by
      rintro v ⟨t, _, rfl⟩
      exact p.getVert_mem_support t
    have intSide : interval ⊆ interior ∪ cut := by
      rintro v ⟨t, ⟨hat, htb⟩, rfl⟩
      by_cases he : a = t
      · exact Or.inr (Or.inl (congrArg p.getVert he.symm))
      by_cases he' : t = b
      · exact Or.inr (Or.inr (congrArg p.getVert he'))
      exact Or.inl ⟨t, ⟨lt_of_le_of_ne hat he, lt_of_le_of_ne htb he'⟩, rfl⟩
    have hDcut : D ⊆ cutᶜ := by
      rintro v (⟨t, ⟨hat, htb⟩, rfl⟩ | ⟨C, hC, hv, _⟩) (he | he)
      · exact (ne_of_gt hat) ((L.isPath i).getVert_injOn (by omega : t ≤ p.length)
          (by omega : a ≤ p.length) he)
      · exact (ne_of_lt htb) ((L.isPath i).getVert_injOn (by omega : t ≤ p.length) hb he)
      · exact hC.subset hv (he ▸ L.rail_subset i (p.getVert_mem_support a))
      · exact hC.subset hv (he ▸ L.rail_subset i (p.getVert_mem_support b))
    have hBinterval : railNeighbours G B ∩ L.vertices ⊆ interval := by
      intro v hv
      obtain ⟨t, ht, ht'⟩ := Walk.mem_support_iff_exists_getVert.mp (hAttach hv)
      have h : attached t := ⟨ht', ht.symm ▸ hv⟩
      exact ⟨t, ⟨ha.trans (Nat.find_min' hA h), (Nat.le_findGreatest ht' h).trans hbi⟩, ht⟩
    have hDclosed : ∀ ⦃u v⦄, u ∈ D → v ∈ cutᶜ → G.Adj u v → v ∈ D := by
      rintro u v (⟨t, ⟨hat, htb⟩, rfl⟩ | ⟨C, hC, hu, hCint⟩) hvCut e
      · have htBound : t ≤ p.length := by omega
        by_cases hvL : v ∈ L.vertices
        · by_contra hv
          by_cases hused : ∃ j, s(p.getVert t, v) ∈ (L.path j).edgeSet
          · obtain ⟨j, hj⟩ := hused
            have hj' := (L.path j).fst_mem_support_of_mem_edges (Walk.mem_edgeSet.mp hj)
            have eq : j = i := by
              by_contra h
              exact Set.disjoint_left.mp (L.disjoint h) hj' (p.getVert_mem_support t)
            subst j
            obtain ⟨s, hs, hs'⟩ := Walk.mem_support_iff_exists_getVert.mp
              (p.snd_mem_support_of_mem_edges (Walk.mem_edgeSet.mp hj))
            have hpos := rail_edge_positions (L.isPath i) htBound hs' (hs.symm ▸ hj)
            have hsI : s ∈ Icc a b := by
              rcases hpos with hs | hs <;> exact ⟨by omega, by omega⟩
            exact (intSide ⟨s, hsI, hs⟩).elim (fun h => hv (Or.inl h)) hvCut
          · have unused j : s(p.getVert t, v) ∉ (L.path j).edgeSet := fun h => hused ⟨j, h⟩
            let E : L.Bridge :=
              .edge _ _ e (L.rail_subset i (p.getVert_mem_support t)) hvL unused
            have hE : E.attachments ⊆ L.rail i := by
              by_contra h
              exact noMark hat htb (Or.inr (Or.inr ⟨E, Or.inl rfl, h⟩))
            exact no_chord L optimal i _ v e (p.getVert_mem_support t) (hE (Or.inr rfl)) unused
        · obtain ⟨C, hC, hvC⟩ := exists_component_on (G := G) (A := L.verticesᶜ) hvL
          let E : L.Bridge := .component C hC
          have htE : p.getVert t ∈ E.attachments :=
            ⟨⟨v, hvC, e.symm⟩, L.rail_subset i (p.getVert_mem_support t)⟩
          have hE : E.attachments ⊆ L.rail i := by
            by_contra h
            exact noMark hat htb (Or.inr (Or.inr ⟨E, htE, h⟩))
          refine Or.inr ⟨C, hC, hvC, fun w hw => ?_⟩
          obtain ⟨s, hs, hs'⟩ := Walk.mem_support_iff_exists_getVert.mp (hE hw)
          have hsBound : s ≤ p.length := hs'
          have hsE : p.getVert s ∈ E.attachments := hs.symm ▸ hw
          have hsI : s ∈ Icc a b := by
            refine ⟨?_, ?_⟩
            · by_contra! h
              have haNot := no_stable_inside L optimal i E hE htBound h hat hsE htE
              exact (ham.resolve_left (by omega)).elim (fun he => by omega) haNot
            · by_contra! h
              have hbNot := no_stable_inside L optimal i E hE hs' htb h htE hsE
              exact (hbm.resolve_left (by omega)).elim (fun he => by omega) hbNot
          exact ⟨s, hsI, hs⟩
      · by_cases hvL : v ∈ L.vertices
        · exact (intSide (hCint ⟨⟨u, hu, e⟩, hvL⟩)).elim (fun h => Or.inl h)
            (fun h => (hvCut h).elim)
        · exact Or.inr ⟨C, hC, hC.closed hu hvL e, hCint⟩
    have hzD : z ∈ D := Or.inr ⟨B, hB, hz, hBinterval⟩
    obtain ⟨C, hC, hzC, hCD⟩ := component_pocket (G := G) hzD hDcut hDclosed
    refine ⟨p.getVert a, p.getVert b, C, p.getVert_mem_support a, p.getVert_mem_support b, hC,
      ⟨z, hzC, hz⟩, Set.disjoint_left.mpr ?_⟩
    intro v hv hv'
    rcases hCD hv with h | ⟨K, hK, hvK, _⟩
    · exact hv'.2 (interiorRail h)
    · exact hK.subset hvK hv'.1
  · let x := left i
    have hBcut : B ⊆ ({x, x} : Set V)ᶜ := by
      intro v hv he
      exact hB.subset hv (he.elim (· ▸ L.rail_subset i (L.left_mem i))
        (· ▸ L.rail_subset i (L.left_mem i)))
    have hclosed : ∀ ⦃u v⦄, u ∈ B → v ∈ ({x, x} : Set V)ᶜ → G.Adj u v → v ∈ B := by
      intro u v hu _ e
      by_cases hv : v ∈ L.vertices
      · have hvB : v ∈ railNeighbours G B ∩ L.vertices := ⟨⟨u, hu, e⟩, hv⟩
        obtain ⟨t, ht, ht'⟩ := Walk.mem_support_iff_exists_getVert.mp (hAttach hvB)
        exact (hA ⟨t, ht', ht.symm ▸ hvB⟩).elim
      · exact hB.closed hu hv e
    exact ⟨x, x, B, L.left_mem i, L.left_mem i, ⟨hBcut, hB.connected, hclosed⟩, ⟨z, hz, hz⟩,
      Set.disjoint_left.mpr (fun _ hv hv' => hB.subset hv hv'.1)⟩

/-- Proper reroutings give the two-vertex pocket conclusion of KNTW Lemma 2.1. -/
theorem kntwbdtw_2_1 : KNTWbdtw_2_1 := by
  intro V ι _ G left right L
  obtain ⟨M, hreach, hOpt⟩ := exists_optimal L
  refine ⟨M, hreach, fun i B hB => ?_⟩
  cases B with
  | edge x y e hx hy hunused =>
      exact (no_chord M hOpt i x y e (hB (Or.inl rfl)) (hB (Or.inr rfl)) hunused).elim
  | component B hC =>
      obtain ⟨x, y, C, hx, hy, hc, hMeet, hDisj⟩ := pocket_of_component M hOpt i hC hB
      exact ⟨x, y, C, hx, hy, hc, hMeet.mono (inter_subset_inter_right _ subset_union_left), hDisj⟩

end Paper2.ExtBridges
