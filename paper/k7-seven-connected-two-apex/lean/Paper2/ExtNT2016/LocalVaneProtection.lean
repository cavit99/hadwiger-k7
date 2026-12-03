module

public import Paper2.ExtNT2016.CutPinwheel
public import Paper2.ExtNT2016.EscapeFaceGeometry
public import Paper2.ExtNT2016.FullCast
public import Paper2.ExtNT2016.JumpFeet
import Paper2.ExtNT2016.CellCross

/-! Preservation of the retained vane bags under a rerouting confined to
the three incident segments and their local exterior components. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

def starVertices (S : LadderSubdivision G) (v : LadderVertex) : Set V :=
  {x | ∃ e, e.incidentTo v ∧ x ∈ segmentVerts S e}

def localExterior (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (v : LadderVertex) : Set V :=
  {x | ∃ C : ExteriorComponent G (S.carrier.verts ∪ range hubs),
    x ∈ componentVerts C ∧ componentFeet S (componentVerts C) ⊆ starVertices S v}

def nonincidentMarks (v : LadderVertex) : Set (Fin 52) :=
  {i | ¬ (markedRung i).incidentTo v}

theorem omitted_nonincidentMarks (v : LadderVertex) : (nonincidentMarks v)ᶜ.ncard ≤ 1 := by
  classical
  rw [Set.ncard_le_one]
  intro i hi j hj
  change ¬ ¬ (markedRung i).incidentTo v at hi
  change ¬ ¬ (markedRung j).incidentTo v at hj
  have column {i : Fin 52} (h : (markedRung i).incidentTo v) : v.2.val = 2 * i.val + 1 := by
    rcases h with h | h
    · exact congrArg (fun w : LadderVertex => w.2.val) h
    · exact congrArg (fun w : LadderVertex => w.2.val) h
  exact Fin.ext (by have := column (not_not.mp hi); have := column (not_not.mp hj); omega)

private theorem interior_off_star {v : LadderVertex} {e : LadderEdge} (he : ¬ e.incidentTo v) :
    Disjoint (S.interior e) (starVertices S v) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨f, hf, hxf⟩
  have hne : e ≠ f := fun h => he (h.symm ▸ hf)
  have hr := S.avoidsBranches e x hx.1 hx.2.1 hx.2.2
  exact S.privateInteriors hne x hx.1 hx.2.1 hx.2.2 hxf
    (fun h => hr ⟨f.start, h.symm⟩) (fun h => hr ⟨f.finish, h.symm⟩)

theorem jumpFoot_on_star_avoids_retained_mark {b : LadderVertex} {x : V} (A : JumpFootChoice S x)
    (hx : x ∈ starVertices S b) (i : nonincidentMarks b) : A.support ≠ some (markedRung i.val) :=
  fun h => Set.disjoint_left.mp (interior_off_star i.property) (A.interior_of_support h) hx

/-- A cell containing the changed branch can have its marked rung
reserved without increasing the single-mark budget for the star. -/
theorem omitted_star_and_cell_marks (b : LadderVertex) (c : Fin 104) (h : b.2 = c ∨ b.2 = c + 1) :
    ((nonincidentMarks b) \ {j | (LadderFace.cell c).uses (markedRung j)})ᶜ.ncard ≤ 1 := by
  classical
  rw [Set.ncard_le_one]
  have col (j : Fin 52) (hj : j ∉ nonincidentMarks b \ {j | (LadderFace.cell c).uses (markedRung j)}) :
      markedColumn j = c ∨ markedColumn j = c + 1 := by
    by_cases hu : (LadderFace.cell c).uses (markedRung j)
    · exact hu
    · have hi : (markedRung j).incidentTo b := by
        by_contra hn
        exact hj ⟨hn, hu⟩
      have he : b.2 = markedColumn j := by
        rcases hi with hi | hi
        · exact congrArg Prod.snd hi
        · exact congrArg Prod.snd hi
      exact he ▸ h
  intro i hi j hj
  have hi' := col i hi
  have hj' := col j hj
  have := i.isLt
  have := j.isLt
  have := c.isLt
  simp only [markedColumn, Fin.ext_iff, Fin.val_add, Fin.val_one] at hi' hj' ⊢
  omega

private theorem star_cannot_contain_both_ends {v : LadderVertex} {e : LadderEdge}
    (he : ¬ e.incidentTo v) :
    ¬ (S.vertex e.start ∈ starVertices S v ∧ S.vertex e.finish ∈ starVertices S v) := by
  rintro ⟨⟨f, hf, hF⟩, ⟨j, hj, hJ⟩⟩
  exact LadderEdge.not_between_neighbours he
    ⟨⟨f, hf, (branch_on_edge S _ _).mp hF⟩, ⟨j, hj, (branch_on_edge S _ _).mp hJ⟩⟩

private theorem carrier_member_is_componentFoot
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs)) {x : V}
    (hx : x ∈ S.carrier.verts) (hB : x ∈ (componentBridge C).verts) :
    x ∈ componentFeet S (componentVerts C) := by
  rcases hB with h | ⟨_, hy⟩
  · exact (componentVerts_outside C h (Or.inl hx)).elim
  · exact ⟨hx, hy⟩

/-- A full link for a rung away from the centre lies outside all
exterior components confined to the centre's original star. -/
theorem vaneExterior_disjoint_localExterior (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (v : LadderVertex)
    (i : nonincidentMarks v) : Disjoint (vaneExterior M i.val) (localExterior S hubs v) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hx, a, hxa⟩ ⟨C, hxC, hC⟩
  rcases hM i.val a with ⟨u, w, hadj, hu, hw, _, hlink⟩ | ⟨D, hlink⟩
  · rw [hlink, subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hxa
    exact hx (hxa.elim (fun h => h ▸ hu) (fun h => h ▸ hw))
  · have hxD : x ∈ componentVerts D :=
      (show x ∈ (componentBridge D).verts from hlink ▸ hxa).resolve_right (fun h => hx h.1)
    have hCD := component_eq_of_mem hxC hxD
    subst D
    rcases M.attachment i.val a with ⟨z, hz, hza⟩ | ⟨hstart, hfinish, _⟩
    · have hz' := carrier_member_is_componentFoot C (S.interior_subset _ hz) (hlink ▸ hza)
      exact Set.disjoint_left.mp (interior_off_star (S := S) i.property) hz (hC hz')
    · have hs := carrier_member_is_componentFoot C (branch_mem_carrier S _) (hlink ▸ hstart)
      have ht := carrier_member_is_componentFoot C (branch_mem_carrier S _) (hlink ▸ hfinish)
      exact star_cannot_contain_both_ends (S := S) i.property ⟨hC hs, hC ht⟩

/-- Rerouting inside a fixed star and its local exterior preserves
connected vane bags for all but the possible incident marked rung. -/
theorem exists_retainedVanes_after_local_rerouting (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (v : LadderVertex)
    (S' : LadderSubdivision G) (hvertices : ∀ w, w ≠ v → S'.vertex w = S.vertex w)
    (hsegments : ∀ e, ¬ e.incidentTo v → segmentVerts S' e = segmentVerts S e)
    (hnew : S'.carrier.verts ⊆ S.carrier.verts ∪ localExterior S hubs v) :
    Nonempty (RetainedVanes S' hubs (nonincidentMarks v)) := by
  classical
  let B (i : nonincidentMarks v) : VaneBag M i.val := Classical.choice (exists_vaneBag M i.val)
  let A := RetainedVanes.ofCast M B
  have hout : Disjoint (range hubs) S'.carrier.verts := by
    apply Set.disjoint_left.mpr
    intro x hx hS'
    rcases hnew hS' with he | ⟨C, hC, _⟩
    · exact Set.disjoint_left.mp M.outside hx he
    · exact componentVerts_outside C hC (Or.inr hx)
  have hstart (i : nonincidentMarks v) :
      S'.vertex (markedRung i.val).start = S.vertex (markedRung i.val).start :=
    hvertices _ (fun he => i.property (Or.inl he.symm))
  have hfinish (i : nonincidentMarks v) :
      S'.vertex (markedRung i.val).finish = S.vertex (markedRung i.val).finish :=
    hvertices _ (fun he => i.property (Or.inr he.symm))
  refine ⟨A.transport hout hstart hfinish ?_ ?_⟩
  · rintro i x ⟨hx, hs, ht⟩
    have hmem : x ∈ segmentVerts S' (markedRung i.val) :=
      (hsegments _ i.property).symm ▸ (show x ∈ segmentVerts S (markedRung i.val) from hx)
    exact ⟨hmem, (hstart i).symm ▸ hs, (hfinish i).symm ▸ ht⟩
  · rintro i x ⟨hx, hS'⟩
    rcases (B i).located hx with hv | hv
    · exact S.interior_subset _ hv
    · exact (hnew hS').resolve_right (Set.disjoint_left.mp (vaneExterior_disjoint_localExterior M hM v i) hv)

end Paper2.ExtNT2016
