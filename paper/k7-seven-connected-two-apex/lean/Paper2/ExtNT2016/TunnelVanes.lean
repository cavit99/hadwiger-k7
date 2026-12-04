module

public import Paper2.ExtNT2016.TunnelCore
public import Paper2.ExtNT2016.RetainedJump
public import Paper2.ExtNT2016.TunnelRetainedJump
public import Paper2.ExtNT2016.LocalVaneProtection
public import Paper2.ExtNT2016.TriadLocalisation
import Paper2.ExtNT2016.CellCross

/-! Protect the vane bags outside the original face of a tunnel
bypass. Noncofacial feet of the detached core give a jump. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

def tunnelKeptMarks (F : LadderFace) : Set (Fin 52) := {j | ¬ F.uses (markedRung j)}

theorem omitted_tunnel_marks (F : LadderFace) : (tunnelKeptMarks F)ᶜ.ncard ≤ 1 := by
  classical
  rw [Set.ncard_le_one]
  intro i hi j hj
  cases F with
  | rim s => exact (hi (fun h => h)).elim
  | cell k =>
    have hi' : markedColumn i = k ∨ markedColumn i = k + 1 := not_not.mp hi
    have hj' : markedColumn j = k ∨ markedColumn j = k + 1 := not_not.mp hj
    have := i.isLt
    have := j.isLt
    have := k.isLt
    simp only [markedColumn, Fin.ext_iff, Fin.val_add, Fin.val_one] at hi' hj' ⊢
    omega

private theorem face_avoids_retained_exterior (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (F : LadderFace)
    (i : tunnelKeptMarks F) (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hC : componentFeet S (componentVerts C) ⊆ F.boundary S) :
    Disjoint (vaneExterior M i.val) (componentVerts C) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hx, a, hxa⟩ hxC
  rcases hM i.val a with ⟨u, v, hadj, hu, hv, _, hlink⟩ | ⟨D, hlink⟩
  · rw [hlink, subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hxa
    exact hx (hxa.elim (fun h => h ▸ hu) (fun h => h ▸ hv))
  · have hxD : x ∈ componentVerts D :=
      (show x ∈ (componentBridge D).verts from hlink ▸ hxa).resolve_right (fun h => hx h.1)
    have he := component_eq_of_mem hxC hxD
    subst D
    have attached {v : V} (hv : v ∈ S.carrier.verts) (hm : v ∈ (M.link i.val a).verts) :
        v ∈ F.boundary S := by
      have hw : v ∈ (componentBridge C).verts := hlink ▸ hm
      rcases hw with he | ⟨_, he⟩
      · exact (componentVerts_outside C he (Or.inl hv)).elim
      · exact hC ⟨hv, he⟩
    apply i.property
    rcases M.attachment i.val a with ⟨u, hu, hum⟩ | ⟨hstart, hfinish, _⟩
    · exact (face_at_interior S hu F).mp (attached (S.interior_subset _ hu) hum)
    · exact TunnelSpan.face_uses_of_two_segment_vertices S (markedRung i.val) F
        (S.vertex.injective.ne (LadderEdge.ends_ne (markedRung i.val)))
        (S.path (markedRung i.val)).start_mem_support (S.path (markedRung i.val)).end_mem_support
        (attached (branch_mem_carrier S _) hstart) (attached (branch_mem_carrier S _) hfinish)

namespace TunnelSpan

/-- Choosing full links on the original ladder protects the vane
bags on every marked rung outside the bypass's original face. -/
theorem retainedVanes_after_reroute (U : TunnelSpan S (range hubs)) (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hbridge : ∀ x ∈ walkInterior U.reroute.bypass,
      ∃ C : ExteriorComponent G (S.carrier.verts ∪ range hubs), x ∈ componentVerts C ∧
        componentFeet S (componentVerts C) ⊆ U.firstFace.boundary S)
    (T : LadderSubdivision G) (hv : T.vertex = S.vertex)
    (ho : ∀ f ≠ U.edge, segmentVerts T f = segmentVerts S f)
    (hs : T.carrier.verts ⊆ S.carrier.verts ∪ walkInterior U.reroute.bypass) :
    Nonempty (RetainedVanes T hubs (tunnelKeptMarks U.firstFace)) := by
  classical
  let B (i : tunnelKeptMarks U.firstFace) : VaneBag M i.val := Classical.choice (exists_vaneBag M i.val)
  let N := RetainedVanes.ofCast M B
  have hout : Disjoint (range hubs) T.carrier.verts := by
    apply Set.disjoint_left.mpr
    intro x hx hxT
    rcases hs hxT with h | h
    · exact Set.disjoint_left.mp M.outside hx h
    · exact U.reroute.exterior h (Or.inr hx)
  refine ⟨N.transport hout (fun i => congrArg (fun f : LadderVertex ↪ V => f (markedRung i.val).start) hv)
    (fun i => congrArg (fun f : LadderVertex ↪ V => f (markedRung i.val).finish) hv) ?_ ?_⟩
  · intro i x hx
    have he : markedRung i.val ≠ U.edge := fun h => i.property (h.symm ▸ U.first_uses)
    exact ⟨(Set.ext_iff.mp (ho _ he) x).mpr hx.1,
      fun h => hx.2.1 (hv ▸ h), fun h => hx.2.2 (hv ▸ h)⟩
  · intro i x hx
    rcases hs hx.2 with h | h
    · exact h
    · obtain ⟨C, hxC, hC⟩ := hbridge x h
      rcases (B i).located hx.1 with hin | hext
      · exact (U.reroute.exterior h (Or.inl (S.interior_subset _ hin))).elim
      · exact (Set.disjoint_left.mp (face_avoids_retained_exterior M hM _ i C hC) hext hxC).elim

private theorem foot_pair_path (T : LadderSubdivision G) {D : Set V}
    (hD : D ⊆ (T.carrier.verts ∪ range hubs)ᶜ) (hconn : (G.induce D).Connected)
    (hout : Disjoint (range hubs) T.carrier.verts)
    {u v : V} (hu : u ∈ T.carrier.verts) (hv : v ∈ T.carrier.verts) (hne : u ≠ v)
    (hua : ∃ a ∈ D, G.Adj u a) (hvb : ∃ b ∈ D, G.Adj v b) :
    ∃ P : OffLadderPath T u v, ∀ x ∈ P.walk.support, x ∉ range hubs := by
  classical
  obtain ⟨a, ha, hua⟩ := hua
  obtain ⟨b, hb, hvb⟩ := hvb
  obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let f : G.induce D →g G := (Embedding.induce _).toHom
  let q : G.Walk a b := p.toPath.val.map f
  have hqD : ∀ x ∈ q.support, x ∈ D := by
    intro x hx
    change x ∈ (p.toPath.val.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact w.property
  have hq : q.IsPath := p.toPath.property.map Subtype.val_injective
  have hqU : u ∉ q.support := fun h => hD (hqD _ h) (Or.inl hu)
  have hqV : v ∉ (q.cons hua).support := by
    rw [Walk.support_cons, List.mem_cons]
    exact fun h => h.elim hne.symm (fun h' => hD (hqD _ h') (Or.inl hv))
  let r := (q.cons hua).concat hvb.symm
  have hr := (hq.cons hqU).concat hqV hvb.symm
  have hlen : 1 < r.length := by
    change 1 < ((q.cons hua).concat hvb.symm).length
    rw [Walk.length_concat, Walk.length_cons]
    omega
  have hs (x : V) (hx : x ∈ r.support) : x = u ∨ x = v ∨ x ∈ D := by
    change x ∈ ((q.cons hua).concat hvb.symm).support at hx
    rw [Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_singleton, List.mem_cons] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr (hqD x hx))
    · exact Or.inr (Or.inl hx)
  let P : OffLadderPath T u v :=
    { walk := r
      isPath := hr
      start_mem := hu
      end_mem := hv
      nontrivial := fun h => hne h.eq
      internal_off := fun x hx hu hv hx' => hD ((hs x hx).resolve_left hu |>.resolve_left hv) (Or.inl hx')
      chord_if_short := fun h => (hlen.ne' h).elim }
  refine ⟨P, ?_⟩
  intro x hx hz
  rcases hs x hx with rfl | rfl | h
  · exact Set.disjoint_left.mp hout hz hu
  · exact Set.disjoint_left.mp hout hz hv
  · exact hD h (Or.inr hz)

private theorem edge_incident_of_two_star_feet (T : LadderSubdivision G)
    {e : LadderEdge} {b : LadderVertex} {x y : V} (hne : x ≠ y)
    (hx : x ∈ segmentVerts T e) (hy : y ∈ segmentVerts T e)
    (hxStar : x ∈ starVertices T b) (hyStar : y ∈ starVertices T b) : e.incidentTo b := by
  by_contra hn
  have ends {z : V} (hz : z ∈ segmentVerts T e) (hStar : z ∈ starVertices T b) :
      z = T.vertex e.start ∨ z = T.vertex e.finish := by
    obtain ⟨f, hf, hzf⟩ := hStar
    by_contra! h
    have hbranch := T.avoidsBranches e z hz h.1 h.2
    have hne : e ≠ f := fun he => hn (he.symm ▸ hf)
    exact T.privateInteriors hne z hz h.1 h.2 hzf
      (fun h => hbranch ⟨f.start, h.symm⟩) (fun h => hbranch ⟨f.finish, h.symm⟩)
  have h : T.vertex e.start ∈ starVertices T b ∧ T.vertex e.finish ∈ starVertices T b := by
    rcases ends hx hxStar with rfl | rfl <;> rcases ends hy hyStar with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨hxStar, hyStar⟩
    · exact ⟨hyStar, hxStar⟩
    · exact (hne rfl).elim
  rcases h with ⟨⟨f, hf, hF⟩, ⟨g, hg, hG⟩⟩
  exact LadderEdge.not_between_neighbours hn
    ⟨⟨f, hf, (branch_on_edge T _ _).mp hF⟩, ⟨g, hg, (branch_on_edge T _ _).mp hG⟩⟩

/-- A tunnel produces a seven-clique minor or a connected exterior
core of a local triad after its span is rerouted. At most the unique
marked rung of the first face is omitted. -/
theorem hasK7Minor_or_rerouted_triad [Finite V] (U : TunnelSpan S (range hubs))
    (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hbridge : ∀ x ∈ walkInterior U.reroute.bypass,
      ∃ C : ExteriorComponent G (S.carrier.verts ∪ range hubs), x ∈ componentVerts C ∧
        componentFeet S (componentVerts C) ⊆ U.firstFace.boundary S) :
    HasK7Minor G ∨ ∃ T : LadderSubdivision G, T.vertex = S.vertex ∧
      (∀ f ≠ U.edge, segmentVerts T f = segmentVerts S f) ∧
      Nonempty (RetainedVanes T hubs (tunnelKeptMarks U.firstFace)) ∧
      U.detached ⊆ (T.carrier.verts ∪ range hubs)ᶜ ∧
      ∃ (s : Fin 2) (i : Fin 104) (x y z : V),
        U.edge.incidentTo (s, i + 1) ∧
        x ∈ U.feet ∧ y ∈ U.feet ∧ z ∈ U.feet ∧
        x ∈ (T.path (.rim s i)).support ∧
        y ∈ (T.path (.rim s (i + 1))).support ∧
        z ∈ (T.path (.rung (i + 1))).support ∧
        ∀ F : LadderFace, ¬ (x ∈ F.boundary T ∧ y ∈ F.boundary T ∧ z ∈ F.boundary T) := by
  classical
  obtain ⟨T, hv, ho, hn, hs, hD, hfeet, hfaces⟩ := U.exists_detached_tunnel_core M.outside
  obtain ⟨B⟩ := U.retainedVanes_after_reroute M hM hbridge T hv ho hs
  have hleft : U.left ∈ segmentVerts T U.edge := by
    rw [hn]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl U.reroute.before.end_mem_support)))
  have hright : U.right ∈ segmentVerts T U.edge := by
    rw [hn]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr U.reroute.after.start_mem_support)
  have h₂ : U.y₂ ∈ U.firstFace.boundary T :=
    (U.boundary_off_segment_iff T ho hn (U.firstFace.boundary_subset S U.y₂_first)
      U.y₂_off_segment U.firstFace).mpr U.y₂_first
  have on_first {w : V} (hw : w ∈ U.feet) :
      w ∈ U.firstFace.boundary T ∨ w = U.y₄ := by
    change w = U.left ∨ w = U.right ∨ w = U.y₂ ∨ w = U.y₄ at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨U.edge, U.first_uses, hleft⟩
    · exact Or.inl ⟨U.edge, U.first_uses, hright⟩
    · exact Or.inl h₂
    · exact Or.inr rfl
  have jump_from_first {u v : V} (hu : u ∈ U.feet) (hv : v ∈ U.feet)
      (huF : u ∈ U.firstFace.boundary T) (hNC : ¬ Cofacial T u v) :
      HasK7Minor G := by
    have hne : u ≠ v := fun he => hNC ⟨U.firstFace, huF, he ▸ huF⟩
    obtain ⟨P, hP⟩ := foot_pair_path T hD U.detached_connected B.outside
      (hfeet hu) (hfeet hv) hne (U.feet_touch_detached u hu) (U.feet_touch_detached v hv)
    obtain ⟨A⟩ := exists_railJumpFeet T (hfeet hu) (hfeet hv) hNC
    exact hasK7Minor_of_retained_jump B (omitted_tunnel_marks _) P A hNC hP
      (fun i h => i.property ((face_at_interior T (A.first.interior_of_support h) _).mp huF))
  by_contra h
  have hfree : ¬ HasK7Minor G := fun hm => h (Or.inl hm)
  have hco : ∀ x ∈ U.feet, ∀ y ∈ U.feet, Cofacial T x y := by
    intro x hx y hy
    by_contra hxy
    rcases on_first hx with hxf | hxe
    · exact hfree (jump_from_first hx hy hxf hxy)
    · rcases on_first hy with hyf | hye
      · exact hfree (jump_from_first hy hx hyf (fun h => by
          obtain ⟨F, hh, hh'⟩ := h
          exact hxy ⟨F, hh', hh⟩))
      · obtain ⟨F, hF⟩ := carrier_has_face T (hfeet hx)
        exact hxy ⟨F, hF, (hxe.trans hye.symm) ▸ hF⟩
  have ht := (face_or_local_triad T U.feet (fun _ hw => hfeet hw) hco).resolve_left
    (fun ⟨F, hF⟩ => hfaces F hF)
  obtain ⟨s, i, x, y, z, hx, hy, hz, hxS, hyS, hzS, htriad⟩ := ht
  have hstar {w : V} (hw : w ∈ U.feet) : w ∈ starVertices T (s, i + 1) := by
    have he := cofacial_with_triad_mem_star T s i hxS hyS hzS htriad
      (hco w hw x hx) (hco w hw y hy) (hco w hw z hz)
    rcases he with he | he | he
    · exact ⟨.rim s i, Or.inr rfl, he⟩
    · exact ⟨.rim s (i + 1), Or.inl rfl, he⟩
    · refine ⟨.rung (i + 1), ?_, he⟩
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hIncident := edge_incident_of_two_star_feet T U.reroute.distinct hleft hright
    (hstar (Or.inl rfl)) (hstar (Or.inr (Or.inl rfl)))
  exact h (Or.inr
    ⟨T, hv, ho, ⟨B⟩, hD, s, i, x, y, z, hIncident, hx, hy, hz, hxS, hyS, hzS, htriad⟩)

/-- The detached tunnel core either gives a jump in its exterior
component or supplies a local triad with pairwise cofacial feet of
that component. Its rerouted ladder still has all but one vane. -/
theorem hasK7Minor_or_local_component [Finite V] (U : TunnelSpan S (range hubs))
    (M : FeasibleMould S hubs) (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hbridge : ∀ x ∈ walkInterior U.reroute.bypass,
      ∃ C : ExteriorComponent G (S.carrier.verts ∪ range hubs), x ∈ componentVerts C ∧
        componentFeet S (componentVerts C) ⊆ U.firstFace.boundary S) :
    HasK7Minor G ∨
      ∃ T : LadderSubdivision G, ∃ C : ExteriorComponent G (T.carrier.verts ∪ range hubs),
        Nonempty (RetainedVanes T hubs (tunnelKeptMarks U.firstFace)) ∧
        (∀ x ∈ componentFeet T (componentVerts C),
          ∀ y ∈ componentFeet T (componentVerts C), Cofacial T x y) ∧
        LocalTriadFeet T (componentFeet T (componentVerts C)) := by
  classical
  rcases U.hasK7Minor_or_rerouted_triad M hM hbridge with hK | ⟨T, _, _, ⟨B⟩, hD, htriad⟩
  · exact Or.inl hK
  obtain ⟨C, hC⟩ := connected_in_component hD U.detached_connected
  obtain ⟨s, i, x, y, z, _, hx, hy, hz, hxS, hyS, hzS, hn⟩ := htriad
  have hcontains (u : V) (hu : u ∈ U.feet) (huT : u ∈ T.carrier.verts) :
      u ∈ componentFeet T (componentVerts C) := by
    obtain ⟨v, hv, hadj⟩ := U.feet_touch_detached u hu
    exact ⟨huT, v, hC hv, hadj⟩
  have htriad' : LocalTriadFeet T (componentFeet T (componentVerts C)) :=
    ⟨s, i, x, y, z, hcontains x hx (segment_subset T (.rim s i) hxS),
      hcontains y hy (segment_subset T (.rim s (i + 1)) hyS),
      hcontains z hz (segment_subset T (.rung (i + 1)) hzS), hxS, hyS, hzS, hn⟩
  by_cases hco : ∀ u ∈ componentFeet T (componentVerts C),
      ∀ v ∈ componentFeet T (componentVerts C), Cofacial T u v
  · exact Or.inr ⟨T, C, ⟨B⟩, hco, htriad'⟩
  · push Not at hco
    obtain ⟨u, hu, v, hv, hncf⟩ := hco
    have hne : u ≠ v := by
      rintro rfl
      obtain ⟨F, hF⟩ := carrier_has_face T hu.1
      exact hncf ⟨F, hF, hF⟩
    obtain ⟨P, hP⟩ := foot_pair_path T (componentVerts_outside C)
      (componentVerts_connected C) B.outside hu.1 hv.1 hne hu.2 hv.2
    obtain ⟨A⟩ := exists_railJumpFeet T hu.1 hv.1 hncf
    exact Or.inl (hasK7Minor_of_retained_jump_with_two_omissions B
      ((omitted_tunnel_marks _).trans (by decide : 1 ≤ 2)) P A hncf hP)

end TunnelSpan

end Paper2.ExtNT2016
