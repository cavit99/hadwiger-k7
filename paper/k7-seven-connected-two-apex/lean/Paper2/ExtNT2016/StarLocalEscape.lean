module

public import Paper2.ExtNT2016.MaximalCoreEscape
public import Paper2.ExtNT2016.CompatibleStar
public import Paper2.ExtNT2016.ProtectedTriadExchange
public import Paper2.ExtNT2016.TriadCoreEscape

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

def starLocalRegion (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (b : LadderVertex) : Set V :=
  starVertices S b ∪ localExterior S hubs b

theorem starArmAt_subset (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (s : Fin 2) (i : Fin 104)
    (j : Fin 3) : {x | x ∈ (starArmAt S s i j).support} ⊆ starLocalRegion S hubs (s, i + 1) :=
  fun x hx => Or.inl ⟨(starEdgeAt s i j).val, (starEdgeAt s i j).property, (starArmAt_mem S s i j x).mp hx⟩

private theorem starLocalRegion_off_hubs (hHub : Disjoint (range hubs) S.carrier.verts) (b : LadderVertex) :
    starLocalRegion S hubs b ⊆ (range hubs)ᶜ := by
  intro x hx hz
  rcases hx with ⟨e, _, h⟩ | ⟨C, hC, _⟩
  · exact Set.disjoint_left.mp hHub hz (segment_subset S e h)
  · exact componentVerts_outside C hC (Or.inr hz)

private theorem region_carrier_mem_star {b : LadderVertex} {x : V}
    (hx : x ∈ starLocalRegion S hubs b) (hc : x ∈ S.carrier.verts) : x ∈ starVertices S b := by
  rcases hx with h | ⟨C, hx, _⟩
  · exact h
  · exact (componentVerts_outside C hx (Or.inl hc)).elim

private theorem branch_beyond_star (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (s : Fin 2)
    (i : Fin 104) : S.vertex (s, i + 1 + 1 + 1) ∉ starLocalRegion S hubs (s, i + 1) := by
  intro h
  obtain ⟨e, he, he'⟩ := region_carrier_mem_star h (branch_mem_carrier S _)
  obtain ⟨j, hj⟩ := (starEdgeAt s i).surjective ⟨e, he⟩
  have heq : (starEdgeAt s i j).val = e := congrArg Subtype.val hj
  rw [← heq] at he'
  have hcol := (branch_on_edge S _ _).mp he'
  have hl (k : Fin 104) (hk : k = i ∨ k = i + 1 ∨ k = i + 1 + 1) :
      i + 1 + 1 + 1 ≠ k := by
    intro he
    have hi := i.isLt
    have hj := k.isLt
    simp only [Fin.ext_iff, Fin.val_add, Fin.val_one] at hk he
    omega
  have columns : ∀ j : Fin 3, ∀ k ∈
      ({((starEdgeAt s i j).val.start).2, ((starEdgeAt s i j).val.finish).2} : Set (Fin 104)),
      k = i ∨ k = i + 1 ∨ k = i + 1 + 1 := by
    intro j k hk
    fin_cases j
    · change k ∈ ({(starEdgeAt s i 0).val.start.2, (starEdgeAt s i 0).val.finish.2} : Set (Fin 104)) at hk
      rw [starEdgeAt_zero] at hk
      exact hk.elim Or.inl (fun h => Or.inr (Or.inl h))
    · change k ∈ ({(starEdgeAt s i 1).val.start.2, (starEdgeAt s i 1).val.finish.2} : Set (Fin 104)) at hk
      rw [starEdgeAt_one] at hk
      exact Or.inr hk
    · change k ∈ ({(starEdgeAt s i 2).val.start.2, (starEdgeAt s i 2).val.finish.2} : Set (Fin 104)) at hk
      rw [starEdgeAt_two] at hk
      exact Or.inr (Or.inl (hk.elim id id))
  exact hl _ (columns j _ (hcol.imp (congrArg Prod.snd) (congrArg Prod.snd))) rfl

private theorem otherEndAt_of_branch {b v : LadderVertex} (e : IncidentEdge b)
    (hv : v ≠ b) (he : e.val.incidentTo v) : v = otherEndAt b e.val := by
  by_cases h : e.val.start = b
  · rw [otherEndAt, ite_eq_left h]
    exact he.resolve_left (fun he => hv (he.trans h))
  · rw [otherEndAt, ite_eq_right h]
    exact he.resolve_right (fun he => hv (he.trans (e.property.resolve_left (Ne.symm h)).symm))

/-- Extend an escape to the old ladder through a nonlocal exterior component,
if its first vertex beyond the local region is exterior. -/
private theorem extend_escape_to_ladder (b : LadderVertex)
    (hHub : Disjoint (range hubs) S.carrier.verts)
    {D : Set V} (hD : D ⊆ starLocalRegion S hubs b)
    {x y : V} (hx : x ∈ D) (hy : y ∈ (starLocalRegion S hubs b)ᶜ ∩ (range hubs)ᶜ)
    (Q : G.Walk x y) (hQ : Q.IsPath) (hQR : walkPrefixVerts Q ⊆ starLocalRegion S hubs b)
    (hQh : ∀ a ∈ Q.support, a ∉ range hubs) (hQa : ∀ a ∈ Q.support, a ≠ x → a ∉ D) :
    ∃ w ∈ S.carrier.verts, w ∉ starLocalRegion S hubs b ∧
      ∃ W : G.Walk x w, W.IsPath ∧
        (∀ a ∈ W.support, a ∉ range hubs) ∧
        (∀ a ∈ W.support, a ≠ x → a ∉ D) ∧
        (∀ a ∈ W.support, a ≠ w → a ∈ starLocalRegion S hubs b ∨ a ∉ S.carrier.verts) := by
  classical
  have hQn : ¬Q.Nil := fun h => hy.1 (h.eq ▸ hD hx)
  have hQreg {a} (ha : a ∈ Q.support) : a ∈ starLocalRegion S hubs b ∨ a = y := by
    rw [← Q.support_dropLast_concat hQn, List.mem_append, List.mem_singleton] at ha
    exact ha.imp (fun h => hQR (show a ∈ walkPrefixVerts Q from h)) id
  by_cases hyS : y ∈ S.carrier.verts
  · exact ⟨y, hyS, hy.1, Q, hQ, hQh, hQa, fun a ha hn => Or.inl ((hQreg ha).resolve_right hn)⟩
  let T := S.carrier.verts ∪ range hubs
  let y' : ↥Tᶜ := ⟨y, fun h => h.elim hyS hy.2⟩
  let C := (delete G T).connectedComponentMk y'
  have hyC : y ∈ componentVerts C := ⟨y', (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
  have hnot : ¬ componentFeet S (componentVerts C) ⊆ starVertices S b :=
    fun h => hy.1 (Or.inr ⟨C, hyC, h⟩)
  have hC : componentVerts C ⊆ (starLocalRegion S hubs b)ᶜ := by
    rintro z hz (⟨e, _, he⟩ | ⟨C', hz', hC'⟩)
    · exact componentVerts_outside C hz (Or.inl (segment_subset S e he))
    · exact hnot (component_eq_of_mem hz hz' ▸ hC')
  have hex : ∃ w ∈ componentFeet S (componentVerts C), w ∉ starVertices S b :=
    not_subset.mp hnot
  obtain ⟨w, ⟨hw, d, hd, hadj⟩, hwOut⟩ := hex
  have hwReg : w ∉ starLocalRegion S hubs b := fun h => hwOut (region_carrier_mem_star h hw)
  obtain ⟨R⟩ := (componentVerts_connected C).preconnected ⟨y, hyC⟩ ⟨d, hd⟩
  let f : G.induce (componentVerts C) →g G := (Embedding.induce _).toHom
  let P : G.Walk y d := R.map f
  have hP {a : V} (ha : a ∈ P.support) : a ∈ componentVerts C := by
    rw [show P.support = R.support.map f from Walk.support_map _ _] at ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.property
  let U := Q.append (P.concat hadj.symm)
  have hU {a : V} (ha : a ∈ U.support) : a ∈ Q.support ∨ a ∈ componentVerts C ∨ a = w := by
    rcases (Walk.mem_support_append_iff _ _).mp ha with h | h
    · exact Or.inl h
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at h
      exact Or.inr (h.imp hP id)
  refine ⟨w, hw, hwReg, U.toPath.val, U.toPath.property, ?_, ?_, ?_⟩
  · intro a ha hz
    rcases hU (U.support_toPath_subset_support ha) with h | h | rfl
    · exact hQh _ h hz
    · exact componentVerts_outside C h (Or.inr hz)
    · exact Set.disjoint_left.mp hHub hz hw
  · intro a ha hn hd'
    rcases hU (U.support_toPath_subset_support ha) with h | h | rfl
    · exact hQa _ h hn hd'
    · exact hC h (hD hd')
    · exact hwReg (hD hd')
  · intro a ha hn
    rcases hU (U.support_toPath_subset_support ha) with h | h | h
    · exact (hQreg h).imp id (fun (he : a = y) haS => hyS (he ▸ haS))
    · exact Or.inr (fun he => componentVerts_outside C h (Or.inl he))
    · exact (hn h).elim

private theorem otherEnd_mem_tail (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104)
    (p : ∀ j, Fin ((starArmAt S s i j).length + 1)) (e : IncidentEdge (s, i + 1)) :
    S.vertex (otherEndAt (s, i + 1) e.val) ∈ tripodOuterTails (starArmAt S s i) p := by
  obtain ⟨j, rfl⟩ := (starEdgeAt s i).surjective e
  exact Set.mem_iUnion.mpr ⟨j, ((starArmAt S s i j).drop _).end_mem_support⟩

def LocalTripodSeed (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (s : Fin 2) (i : Fin 104) : Prop :=
    ∃ (p : ∀ j, Fin ((starArmAt S s i j).length + 1))
      (C : TripodCores G (fun j => (starArmAt S s i j).getVert (p j).val)
        (starLocalRegion S hubs (s, i + 1))),
      Disjoint C.first (tripodOuterTails (starArmAt S s i) p) ∧
      Disjoint C.second (tripodOuterTails (starArmAt S s i) p)

/-- Two disjoint cores with the same three star feet produce a
jump after rerouting within the star and its local exterior. -/
theorem exists_rerouted_star_jump [Finite V] (hHub : Disjoint (range hubs) S.carrier.verts)
    (hc : IsKConnected 6 G) (s : Fin 2) (i : Fin 104) (seed : LocalTripodSeed S hubs s i) :
    ∃ (S' : LadderSubdivision G) (u w : V) (P : OffLadderPath S' u w),
      (∀ v, v ≠ (s, i + 1) → S'.vertex v = S.vertex v) ∧
      (∀ e, ¬ e.incidentTo (s, i + 1) → segmentVerts S' e = segmentVerts S e) ∧
      S'.carrier.verts ⊆ S.carrier.verts ∪ localExterior S hubs (s, i + 1) ∧
      (¬ Cofacial S' u w) ∧ u ∈ starVertices S' (s, i + 1) ∧
      ∀ a ∈ P.walk.support, a ∉ range hubs := by
  classical
  let b : LadderVertex := (s, i + 1)
  let P := starArmAt S s i
  let U := starLocalRegion S hubs b
  have hUH : U ⊆ (range hubs)ᶜ := starLocalRegion_off_hubs hHub b
  have hP (j : Fin 3) : {v | v ∈ (P j).support} ⊆ U := starArmAt_subset S hubs s i j
  have hcard : (range hubs).ncard + 3 < 6 := by
    rw [ncard_range_of_injective hubs.injective, Nat.card_fin]
    decide
  have hUout : (Uᶜ ∩ (range hubs)ᶜ).Nonempty := ⟨S.vertex (s, i + 1 + 1 + 1),
    branch_beyond_star S hubs s i, fun h => Set.disjoint_left.mp hHub h (branch_mem_carrier S _)⟩
  obtain ⟨p, C, hf, hs, x, hx, y, hy, Q, hQ, hQR, hQA⟩ :=
    exists_escape_from_maximal_tripod_cores hc P (starArmAt_path S s i) (starArmAt_meet S s i)
      hUH hcard hP hUout seed
  let T := tripodOuterTails P p
  let E := C.first ∪ C.second ∪ T
  let f := starEdgeAt s i
  let foot : IncidentEdge b ↪ V :=
    f.symm.toEmbedding.trans ⟨fun j => (P j).getVert (p j).val, C.feet_distinct⟩
  let tail (e : IncidentEdge b) : G.Walk (foot e) (S.vertex (otherEndAt b e.val)) :=
    ((P (f.symm e)).drop (p (f.symm e)).val).copy rfl
      (congrArg (fun a : IncidentEdge b => S.vertex (otherEndAt b a.val)) (f.apply_symm_apply e))
  have hTail (e : IncidentEdge b) {v : V} : v ∈ (tail e).support ↔
      v ∈ ((P (f.symm e)).drop (p (f.symm e)).val).support := by
    exact congrArg (fun l : List V => v ∈ l) (Walk.support_copy _ _ _) |>.to_iff
  have htailSub (e : IncidentEdge b) : {v | v ∈ (tail e).support} ⊆ T :=
    fun v hv => Set.mem_iUnion.mpr ⟨f.symm e, (hTail e).mp hv⟩
  have hT : T ⊆ U := by
    intro v hv
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
    exact hP j ((Walk.isSubwalk_drop _ _).support_subset hj)
  have hfixed (v : LadderVertex) (hv : v ≠ b) (h : S.vertex v ∈ U) : S.vertex v ∈ T := by
    obtain ⟨e, he, he'⟩ := region_carrier_mem_star h (branch_mem_carrier S _)
    have heq := otherEndAt_of_branch ⟨e, he⟩ hv ((branch_on_edge S v e).mp he')
    exact heq.symm ▸ otherEnd_mem_tail S s i p ⟨e, he⟩
  have hunchanged (e : LadderEdge) (he : ¬ e.incidentTo b) {v : V}
      (hv : v ∈ U) (h : v ∈ segmentVerts S e) : v ∈ T := by
    obtain ⟨d, hd, h'⟩ := region_carrier_mem_star hv (segment_subset S e h)
    have hne : e ≠ d := fun eq => he (show e.incidentTo b from eq.symm ▸ hd)
    rcases end_of_common_segments S hne h h' with rfl | rfl
    · exact hfixed e.start (fun he' => he (Or.inl he'.symm)) hv
    · exact hfixed e.finish (fun he' => he (Or.inr he'.symm)) hv
  let : Finite (IncidentEdge b) := Finite.of_surjective f f.surjective
  have hthree : Nat.card (IncidentEdge b) ≤ 3 := by
    rw [← Nat.card_congr f, Nat.card_fin]
  obtain ⟨A, hfoot, hcentre, hAtail, hAarm⟩ := exists_compatibleStar_of_core hthree
    C.second C.second_connected foot tail
    (fun e => by
      rw [Walk.isPath_def, show (tail e).support =
        ((P (f.symm e)).drop (p (f.symm e)).val).support from Walk.support_copy _ _ _]
      exact ((starArmAt_path S s i (f.symm e)).drop (p (f.symm e)).val).support_nodup)
    (fun e v hv => by
      have hv' := (starArmAt_mem S s i (f.symm e) v).mp
        ((Walk.isSubwalk_drop _ _).support_subset ((hTail e).mp hv))
      exact (f.apply_symm_apply e) ▸ hv')
    (fun e e' hne => by
      apply Set.disjoint_left.mpr
      exact fun v hv hw => Set.disjoint_left.mp (tripod_tails_disjoint P (starArmAt_path S s i)
        (starArmAt_meet S s i) p C.feet_distinct (fun he => hne (f.symm.injective he)))
        ((hTail e).mp hv) ((hTail e').mp hw))
    (fun e => hs.mono_right (htailSub e))
    (fun e he => Set.disjoint_left.mpr fun _ hv hw => Set.disjoint_left.mp hs hv (hunchanged e he (C.second_subset hv) hw))
    (fun v hv h => Set.disjoint_left.mp hs h (hfixed v hv (C.second_subset h)))
    (fun e => C.second_attaches (f.symm e))
  have hATail (e : IncidentEdge b) : {a | a ∈ (A.tail e).support} ⊆ T := by
    intro a ha
    apply htailSub e
    exact (Walk.mem_verts_toSubgraph _).mp (hAtail e ▸ (Walk.mem_verts_toSubgraph _).mpr ha)
  have hfootT (e : IncidentEdge b) : A.foot e ∈ T := hATail e (A.tail e).start_mem_support
  have hAarmU (e : IncidentEdge b) {a : V} (ha : a ∈ (A.arm e).support) : a ∈ C.second ∪ T :=
    (hAarm e a ha).imp id (fun (h : a = foot e) => h.symm ▸ (hfoot ▸ hfootT e))
  have hAinc {a : V} (e : IncidentEdge b) (ha : a ∈ segmentVerts A.replace e.val) :
      a ∈ C.second ∪ T :=
    ((A.replace_mem_incident e a).mp ha).elim (fun h => hAarmU e h) (fun h => Or.inr (hATail e h))
  have hS' {a : V} (ha : a ∈ A.replace.carrier.verts) : a ∈ C.second ∪ T ∨
      ∃ e, ¬ e.incidentTo b ∧ a ∈ segmentVerts S e := by
    obtain ⟨e, he⟩ := mem_segment_of_carrier ha
    by_cases hi : e.incidentTo b
    · exact Or.inl (hAinc ⟨e, hi⟩ he)
    · exact Or.inr ⟨e, hi, A.replace_segmentVerts hi ▸ he⟩
  have hCfirst : C.first ⊆ (A.replace.carrier.verts ∪ range hubs)ᶜ := by
    rintro a ha (ha' | ha')
    · rcases hS' ha' with h | ⟨e, he, h⟩
      · exact h.elim (Set.disjoint_left.mp C.disjoint ha) (Set.disjoint_left.mp hf ha)
      · exact Set.disjoint_left.mp hf ha (hunchanged e he (C.first_subset ha) h)
    · exact hUH (C.first_subset ha) ha'
  have hNew : A.replace.carrier.verts ⊆ S.carrier.verts ∪ localExterior S hubs b := by
    intro a ha
    rcases hS' ha with h | ⟨e, _, h⟩
    · rcases (h.elim (fun h => C.second_subset h) (fun h => hT h)) with ⟨e, _, he⟩ | h
      · exact Or.inl (segment_subset S e he)
      · exact Or.inr h
    · exact Or.inl (segment_subset S e h)
  have hHub' : Disjoint (range hubs) A.replace.carrier.verts :=
    Set.disjoint_left.mpr fun _ hz ha => (hNew ha).elim
      (Set.disjoint_left.mp hHub hz) (fun h => hUH (Or.inr h) hz)
  obtain ⟨w, hw, hwU, W, hW, hWh, hWA, hWU⟩ := extend_escape_to_ladder b hHub
    (show E ⊆ U from union_subset (union_subset C.first_subset C.second_subset) hT)
    (show x ∈ E from Or.inl (Or.inl hx)) hy Q hQ hQR (by
      intro a ha h
      by_cases he : a = y
      · exact hy.2 (he ▸ h)
      · have hn : ¬Q.Nil := fun hn => hy.1 (hn.eq ▸ C.first_subset hx)
        have hs := (Walk.support_dropLast_concat hn).symm ▸ ha
        exact hUH (hQR ((List.mem_append.mp hs).resolve_right
          (fun h => he (List.mem_singleton.mp h)))) h) hQA
  have hw' : w ∈ A.replace.carrier.verts := by
    obtain ⟨e, he⟩ := mem_segment_of_carrier hw
    have h := A.replace_segmentVerts (fun hi => hwU (Or.inl ⟨e, hi, he⟩))
    have hwE : w ∈ segmentVerts A.replace e := h.symm ▸ he
    exact segment_subset A.replace e hwE
  have hfootMem (j : Fin 3) : A.foot (f j) ∈ segmentVerts A.replace (f j).val :=
    (A.replace_mem_incident (f j) _).mpr (Or.inr (A.tail (f j)).start_mem_support)
  have hfootNe (j : Fin 3) : A.foot (f j) ≠ A.replace.vertex b := by
    rw [A.replace_vertex_centre]
    exact fun h => Set.disjoint_left.mp hs hcentre (h ▸ hfootT (f j))
  have h₀ : A.foot (f 0) ∈ (A.replace.path (.rim s i)).support := by
    have h := hfootMem 0
    rw [show (f 0).val = .rim s i from starEdgeAt_zero s i] at h
    exact h
  have h₁ : A.foot (f 1) ∈ (A.replace.path (.rim s (i + 1))).support := by
    have h := hfootMem 1
    rw [show (f 1).val = .rim s (i + 1) from starEdgeAt_one s i] at h
    exact h
  have h₂ : A.foot (f 2) ∈ (A.replace.path (.rung (i + 1))).support := by
    have h := hfootMem 2
    rw [show (f 2).val = .rung (i + 1) from starEdgeAt_two s i] at h
    exact h
  suffices hJump : ∃ u, ∃ P : OffLadderPath A.replace u w,
      (¬ Cofacial A.replace u w) ∧ u ∈ starVertices A.replace (s, i + 1) ∧
      ∀ a ∈ P.walk.support, a ∉ range hubs by
    obtain ⟨u, P, hP, hu, hh⟩ := hJump
    exact ⟨A.replace, u, w, P, fun _ => A.replace_vertex_of_ne, fun _ => A.replace_segmentVerts,
      hNew, hP, hu, hh⟩
  refine exists_jump_of_triad_core_escape s i hHub' h₀ h₁ h₂
    (star_feet_not_on_one_face A.replace s i h₀ h₁ h₂ (hfootNe 0) (hfootNe 1) (hfootNe 2))
    C.first hCfirst C.first_connected ?_ hx hw' ?_ W hW ?_ ?_ hWh
  · intro a ha
    have hattach (j : Fin 3) : ∃ d ∈ C.first, G.Adj (A.foot (f j)) d := by
      obtain ⟨d, hd, hj⟩ := C.first_attaches j
      refine ⟨d, hd, ?_⟩
      rw [hfoot]
      change G.Adj ((P (f.symm (f j))).getVert (p (f.symm (f j))).val) d
      rw [f.symm_apply_apply j]
      exact hj.symm
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hattach 0
    · exact hattach 1
    · exact hattach 2
  · rintro ⟨e, he, hw⟩
    exact hwU ((hAinc ⟨e, he⟩ hw).elim (fun h => C.second_subset h) (fun h => hT h))
  · exact fun a ha hax h => hWA a ha hax (Or.inl (Or.inl h))
  · intro a ha haw hS
    have hax : a ≠ x := fun h => hCfirst hx (Or.inl (h ▸ hS))
    rcases hS' hS with ha' | ⟨e, he, ha'⟩
    · exact hWA a ha hax (ha'.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr h))
    · exact (hWU a ha haw).elim
        (fun h => hWA a ha hax (Or.inr (hunchanged e he h ha')))
        (fun h => h (segment_subset S e ha'))

/-- Two disjoint cores with the same star feet force a seven-clique minor
in a six-connected full cast. -/
theorem hasK7Minor_of_local_tripod_cores [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hc : IsKConnected 6 G)
    (s : Fin 2) (i : Fin 104) (seed : LocalTripodSeed S hubs s i) : HasK7Minor G := by
  obtain ⟨T, _, _, P, hv, hs, hnew, hco, hu, hP⟩ := exists_rerouted_star_jump M.outside hc s i seed
  obtain ⟨B⟩ := exists_retainedVanes_after_local_rerouting M hM (s, i + 1) T hv hs hnew
  obtain ⟨A⟩ := exists_railJumpFeet T P.start_mem P.end_mem hco
  exact hasK7Minor_of_retained_jump B (omitted_nonincidentMarks _) P A hco hP
    (fun j => jumpFoot_on_star_avoids_retained_mark _ hu j)

theorem exists_local_tripod_seed
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hco : ∀ x ∈ componentFeet S (componentVerts C),
      ∀ y ∈ componentFeet S (componentVerts C), Cofacial S x y)
    (htriad : LocalTriadFeet S (componentFeet S (componentVerts C))) :
    ∃ s i, LocalTripodSeed S hubs s i := by
  obtain ⟨s, i, f, hf, hfc, hff, hLocal⟩ := localTriad_star_attachments C hco htriad
  let P := starArmAt S s i
  let k := starEdgeAt s i
  have hmem (j : Fin 3) : f (k j) ∈ (P j).support := (starArmAt_mem S s i j _).mpr (hf (k j))
  have hex (j : Fin 3) : ∃ n : Fin ((P j).length + 1), (P j).getVert n.val = f (k j) := by
    obtain ⟨n, hn, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem j)
    exact ⟨⟨n, Nat.lt_succ_of_le hle⟩, hn⟩
  choose p hp using hex
  have hpos (j : Fin 3) : 0 < (p j).val := by
    by_contra! h
    have he : (p j).val = 0 := by omega
    exact hfc (k j) ((hp j).symm.trans (he ▸ (P j).getVert_zero))
  have hD : componentVerts C ⊆ starLocalRegion S hubs (s, i + 1) :=
    fun _ h => Or.inr ⟨C, h, hLocal⟩
  have hDdisj (j : Fin 3) : Disjoint (componentVerts C) {x | x ∈ (P j).support} := by
    apply Set.disjoint_left.mpr
    exact fun x hx h => componentVerts_outside C hx
      (Or.inl (segment_subset S (k j).val ((starArmAt_mem S s i j x).mp h)))
  have hDFeet (j : Fin 3) : ∃ x ∈ componentVerts C, G.Adj x ((P j).getVert (p j).val) := by
    obtain ⟨a, ha, he⟩ := (hff (k j)).2
    exact ⟨a, ha, (hp j).symm ▸ he.symm⟩
  obtain ⟨D, _, h₁, h₂⟩ := exists_initial_tripod_cores P (starArmAt_path S s i)
    (starArmAt_meet S s i) p hpos (starArmAt_subset S hubs s i)
    (componentVerts_connected C) hD hDdisj hDFeet
  exact ⟨s, i, p, D, h₁, h₂⟩

/-- A local triad in a full cast gives the two starting cores and hence
a seven-clique minor, provided its component has pairwise cofacial feet. -/
theorem hasK7Minor_of_localTriad [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hc : IsKConnected 6 G)
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hco : ∀ x ∈ componentFeet S (componentVerts C),
      ∀ y ∈ componentFeet S (componentVerts C), Cofacial S x y)
    (htriad : LocalTriadFeet S (componentFeet S (componentVerts C))) : HasK7Minor G := by
  obtain ⟨s, i, hseed⟩ := exists_local_tripod_seed C hco htriad
  exact hasK7Minor_of_local_tripod_cores M hM hc s i hseed

end Paper2.ExtNT2016
