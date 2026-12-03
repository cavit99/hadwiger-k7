module

public import Paper2.ExtNT2016.Rigidity
public import Paper2.ExtNT2016.LadderFaces

/-! Segment constraints for a cross formed by an escape from a local tripod. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

def _root_.Paper2.OrdinaryPinwheel.LadderEdge.incidentTo (e : LadderEdge) (v : LadderVertex) : Prop :=
  v = e.start ∨ v = e.finish

private def branchColour (v : LadderVertex) : ℕ := (v.1.val + v.2.val) % 2

private theorem branchColour_lt (v : LadderVertex) : branchColour v < 2 :=
  Nat.mod_lt _ (by decide)

private theorem edge_colours (e : LadderEdge) : branchColour e.start ≠ branchColour e.finish := by
  cases e with
  | rung i =>
    change (0 + i.val) % 2 ≠ (1 + i.val) % 2
    omega
  | rim s i =>
    change (s.val + i.val) % 2 ≠ (s.val + (i + 1).val) % 2
    rw [Fin.val_add, Fin.val_one]
    have := i.isLt
    omega

private theorem edge_colours_of_incident {e : LadderEdge} {u v : LadderVertex}
    (hu : e.incidentTo u) (hv : e.incidentTo v) (hne : u ≠ v) :
    branchColour u ≠ branchColour v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (hne (hu.trans hv.symm)).elim
  · rw [hu, hv]
    exact edge_colours e
  · rw [hu, hv]
    exact (edge_colours e).symm
  · exact (hne (hu.trans hv.symm)).elim

/-- Both ends of an edge away from a branch vertex cannot be neighbours
of that vertex. -/
theorem LadderEdge.not_between_neighbours {e : LadderEdge} {v : LadderVertex}
    (hne : ¬ e.incidentTo v) :
    ¬ ((∃ f : LadderEdge, f.incidentTo v ∧ f.incidentTo e.start) ∧
      (∃ f : LadderEdge, f.incidentTo v ∧ f.incidentTo e.finish)) := by
  rintro ⟨⟨f, hfv, hfs⟩, ⟨g, hgv, hgt⟩⟩
  have hs := edge_colours_of_incident hfv hfs (fun h => hne (Or.inl h))
  have ht := edge_colours_of_incident hgv hgt (fun h => hne (Or.inr h))
  have he := edge_colours e
  have hc := branchColour_lt v
  have hcs := branchColour_lt e.start
  have hct := branchColour_lt e.finish
  omega

private theorem incident_branch_on_segment (S : LadderSubdivision G) {e : LadderEdge} {v : LadderVertex}
    (h : e.incidentTo v) : S.vertex v ∈ segmentVerts S e :=
  (branch_on_edge S v e).mpr h

private theorem only_incident_segment_of_interior (S : LadderSubdivision G) {e f : LadderEdge}
    {x : V} (hx : x ∈ S.interior e) (hf : x ∈ segmentVerts S f) : f = e := by
  by_contra hne
  have hb := S.avoidsBranches e x hx.1 hx.2.1 hx.2.2
  exact S.privateInteriors (fun h => hne h.symm) x hx.1 hx.2.1 hx.2.2 hf
    (fun h => hb ⟨f.start, h.symm⟩) (fun h => hb ⟨f.finish, h.symm⟩)

private theorem common_feet_of_distinct_segments (S : LadderSubdivision G)
    {e f : LadderEdge} (hne : e ≠ f) {x : V}
    (he : x ∈ segmentVerts S e) (hf : x ∈ segmentVerts S f) :
    ∃ w, x = S.vertex w ∧ e.incidentTo w ∧ f.incidentTo w := by
  have h : x = S.vertex e.start ∨ x = S.vertex e.finish := by
    by_contra! h
    have hb := S.avoidsBranches e x he h.1 h.2
    exact S.privateInteriors hne x he h.1 h.2 hf
      (fun hh => hb ⟨f.start, hh.symm⟩) (fun hh => hb ⟨f.finish, hh.symm⟩)
  rcases h with h | h
  · exact ⟨e.start, h, Or.inl rfl, (branch_on_edge S _ _).mp (h ▸ hf)⟩
  · exact ⟨e.finish, h, Or.inr rfl, (branch_on_edge S _ _).mp (h ▸ hf)⟩

private theorem shared_centre_other_foot (S : LadderSubdivision G) {v : LadderVertex}
    {e f : LadderEdge} (he : e.incidentTo v) (hf : f.incidentTo v) (hne : e ≠ f)
    {a : V} (ha : a ∈ segmentVerts S e) (hne' : a ≠ S.vertex v) :
    a ∉ segmentVerts S f := by
  intro ha'
  exact hne (segment_eq_of_two_common S hne' ha (incident_branch_on_segment S he)
    ha' (incident_branch_on_segment S hf))

private theorem cannot_join_feet_of_distinct_legs (S : LadderSubdivision G) {v : LadderVertex}
    {e₁ e₂ : LadderEdge} (h₁ : e₁.incidentTo v) (h₂ : e₂.incidentTo v) (h₁₂ : e₁ ≠ e₂)
    {a b : V} (hA : a ∈ segmentVerts S e₁) (hB : b ∈ segmentVerts S e₂)
    (hAv : a ≠ S.vertex v) (hBv : b ≠ S.vertex v) (f : LadderEdge) :
    ¬ (a ∈ segmentVerts S f ∧ b ∈ segmentVerts S f) := by
  rintro ⟨haf, hbf⟩
  have hnef₁ : e₁ ≠ f := fun h =>
    shared_centre_other_foot S h₂ h₁ h₁₂.symm hB hBv (h.symm ▸ hbf)
  have hnef₂ : e₂ ≠ f := fun h =>
    shared_centre_other_foot S h₁ h₂ h₁₂ hA hAv (h.symm ▸ haf)
  obtain ⟨u, hu, he₁u, hfu⟩ := common_feet_of_distinct_segments S hnef₁ hA haf
  obtain ⟨w, hw, he₂w, hfw⟩ := common_feet_of_distinct_segments S hnef₂ hB hbf
  have huv : u ≠ v := fun h => hAv (hu.trans (congrArg S.vertex h))
  have hwv : w ≠ v := fun h => hBv (hw.trans (congrArg S.vertex h))
  have huw : u ≠ w := fun h => shared_centre_other_foot S h₁ h₂ h₁₂ hA hAv
    ((hu.trans ((congrArg S.vertex h).trans hw.symm)).symm ▸ hB)
  have hc₁ := edge_colours_of_incident h₁ he₁u huv.symm
  have hc₂ := edge_colours_of_incident h₂ he₂w hwv.symm
  have hc₃ := edge_colours_of_incident hfu hfw huw
  have hv := branchColour_lt v
  have hu := branchColour_lt u
  have hw := branchColour_lt w
  omega

private theorem escape_segment_not_incident_to_leg (S : LadderSubdivision G) {v : LadderVertex}
    {e₁ e₂ : LadderEdge} (h₁ : e₁.incidentTo v) (h₂ : e₂.incidentTo v) (h₁₂ : e₁ ≠ e₂)
    {b y : V} (hB : b ∈ segmentVerts S e₂) (hBv : b ≠ S.vertex v)
    (hy : ∀ e : LadderEdge, e.incidentTo v → y ∉ segmentVerts S e)
    {f : LadderEdge} (hbf : b ∈ segmentVerts S f) (hyf : y ∈ segmentVerts S f) :
    ¬ ∃ z, e₁.incidentTo z ∧ f.incidentTo z := by
  rintro ⟨z, h₁z, hfz⟩
  have hfv : ¬ f.incidentTo v := fun h => hy f h hyf
  have hzv : z ≠ v := fun h => hfv (h ▸ hfz)
  have hneq : e₂ ≠ f := fun h => hfv (h ▸ h₂)
  obtain ⟨w, hw, h₂w, hfw⟩ := common_feet_of_distinct_segments S hneq hB hbf
  have hwv : w ≠ v := fun h => hfv (h ▸ hfw)
  have hwz : w ≠ z := by
    intro h
    apply shared_centre_other_foot S h₂ h₁ h₁₂.symm hB hBv
    exact hw.symm ▸ incident_branch_on_segment S (h.symm ▸ h₁z)
  have hcvz := edge_colours_of_incident h₁ h₁z hzv.symm
  have hcvw := edge_colours_of_incident h₂ h₂w hwv.symm
  have hcwz := edge_colours_of_incident hfw hfz hwz
  have hc₁ := branchColour_lt v
  have hc₂ := branchColour_lt z
  have hc₃ := branchColour_lt w
  omega

/-- A connector from inside the retained tripod and a path between
two leaves of its replacement tripod satisfy both free-cross
conditions when their feet alternate on a common face. The conclusion
is independent of whether that face is a cell or a rim. -/
theorem escape_feet_are_free (S : LadderSubdivision G) {v : LadderVertex}
    {e₁ e₂ : LadderEdge} (h₁ : e₁.incidentTo v) (h₂ : e₂.incidentTo v) (h₁₂ : e₁ ≠ e₂)
    {a b x y : V} (hA : a ∈ segmentVerts S e₁) (hB : b ∈ segmentVerts S e₂)
    (hAv : a ≠ S.vertex v) (hBv : b ≠ S.vertex v)
    (hx : x = S.vertex v ∨ x ∈ S.interior e₁ ∨ x ∈ S.interior e₂)
    (hy : ∀ e : LadderEdge, e.incidentTo v → y ∉ segmentVerts S e) :
    (∀ e, ¬ (a ∈ segmentVerts S e ∧ b ∈ segmentVerts S e)) ∧
    (∀ e, ¬ (x ∈ segmentVerts S e ∧ y ∈ segmentVerts S e)) ∧
    ∀ e f, (∃ z, e.incidentTo z ∧ f.incidentTo z) →
      ¬ ({a, b, x, y} : Set V) ⊆ segmentVerts S e ∪ segmentVerts S f := by
  have hab := cannot_join_feet_of_distinct_legs S h₁ h₂ h₁₂ hA hB hAv hBv
  have hxincident (e : LadderEdge) (hxe : x ∈ segmentVerts S e) : e.incidentTo v := by
    rcases hx with h | h | h
    · exact (branch_on_edge S v e).mp (h ▸ hxe)
    · exact (only_incident_segment_of_interior S h hxe).symm ▸ h₁
    · exact (only_incident_segment_of_interior S h hxe).symm ▸ h₂
  have hxy (e : LadderEdge) : ¬ (x ∈ segmentVerts S e ∧ y ∈ segmentVerts S e) :=
    fun ⟨hxe, hye⟩ => hy e (hxincident e hxe) hye
  refine ⟨hab, hxy, fun e f hMeet hFour => ?_⟩
  have impossible (e f : LadderEdge) (hMeet : ∃ z, e.incidentTo z ∧ f.incidentTo z)
      (hA' : a ∈ segmentVerts S e ∪ segmentVerts S f)
      (hB' : b ∈ segmentVerts S e ∪ segmentVerts S f)
      (hX' : x ∈ segmentVerts S e ∪ segmentVerts S f)
      (hyf : y ∈ segmentVerts S f) : False := by
    have hxe := hX'.resolve_right (fun h => hxy f ⟨h, hyf⟩)
    have he := hxincident e hxe
    by_cases he₁ : e = e₁
    · subst e
      have hbf := hB'.resolve_left (shared_centre_other_foot S h₂ h₁ h₁₂.symm hB hBv)
      exact escape_segment_not_incident_to_leg S h₁ h₂ h₁₂ hB hBv hy hbf hyf hMeet
    · by_cases he₂ : e = e₂
      · subst e
        have haf := hA'.resolve_left (shared_centre_other_foot S h₁ h₂ h₁₂ hA hAv)
        exact escape_segment_not_incident_to_leg S h₂ h₁ h₁₂.symm hA hAv hy haf hyf hMeet
      · have haf := hA'.resolve_left (shared_centre_other_foot S h₁ he (fun h => he₁ h.symm) hA hAv)
        have hbf := hB'.resolve_left (shared_centre_other_foot S h₂ he (fun h => he₂ h.symm) hB hBv)
        exact hab f ⟨haf, hbf⟩
  have hA' := hFour (show a ∈ ({a, b, x, y} : Set V) by simp)
  have hB' := hFour (show b ∈ ({a, b, x, y} : Set V) by simp)
  have hX' := hFour (show x ∈ ({a, b, x, y} : Set V) by simp)
  rcases hFour (show y ∈ ({a, b, x, y} : Set V) by simp) with hye | hyf
  · obtain ⟨z, hez, hfz⟩ := hMeet
    rw [union_comm] at hA' hB' hX'
    exact impossible f e ⟨z, hfz, hez⟩ hA' hB' hX' hye
  · exact impossible e f hMeet hA' hB' hX' hyf

end Paper2.ExtNT2016
