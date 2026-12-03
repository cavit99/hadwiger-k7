module

public import Paper2.ExtNT2016.EscapeFaceGeometry

/-! A change of centre at a branch vertex of the circular ladder.
The three paths from the new centre are joined to the old outer tails. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

abbrev IncidentEdge (b : LadderVertex) := {e : LadderEdge // e.incidentTo b}

def otherEndAt (b : LadderVertex) (e : LadderEdge) : LadderVertex :=
  if e.start = b then e.finish else e.start

/-- For each segment incident with the specified branch label, choose
a foot away from the old centre and a new path to that foot. -/
structure LadderStarArms (S : LadderSubdivision G) (b : LadderVertex) where
  centre : V
  centre_off : centre ∉ S.carrier.verts
  foot : IncidentEdge b → V
  foot_on : ∀ e, foot e ∈ (S.path e.val).support
  foot_away : ∀ e, foot e ≠ S.vertex b
  arm : ∀ e, G.Walk centre (foot e)
  arm_path : ∀ e, (arm e).IsPath
  arm_off : ∀ e x, x ∈ (arm e).support → x ≠ foot e → x ∉ S.carrier.verts
  arms_meet : ∀ ⦃e f⦄, e ≠ f → ∀ x, x ∈ (arm e).support → x ∈ (arm f).support → x = centre

namespace LadderStarArms

variable {S : LadderSubdivision G} {b : LadderVertex}

private def oldArm (S : LadderSubdivision G) (e : IncidentEdge b) :
    G.Walk (S.vertex b) (S.vertex (otherEndAt b e.val)) :=
  if h : e.val.start = b then
    (S.path e.val).copy (congrArg S.vertex h) (by simp [otherEndAt, h])
  else
    (S.path e.val).reverse.copy
      (congrArg S.vertex (e.property.resolve_left (fun he => h he.symm)).symm)
      (by simp [otherEndAt, h])

private theorem mem_oldArm_support (S : LadderSubdivision G) (e : IncidentEdge b) (x : V) :
    x ∈ (oldArm S e).support ↔ x ∈ (S.path e.val).support := by
  unfold oldArm
  split_ifs <;> simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse]

private theorem oldArm_isPath (S : LadderSubdivision G) (e : IncidentEdge b) :
    (oldArm S e).IsPath := by
  unfold oldArm
  split_ifs <;> simp only [Walk.isPath_def, Walk.support_copy, Walk.support_reverse, List.nodup_reverse]
    <;> exact (S.isPath e.val).support_nodup

private noncomputable def oldTail (A : LadderStarArms S b) (e : IncidentEdge b) :
    G.Walk (A.foot e) (S.vertex (otherEndAt b e.val)) := by
  classical
  exact (oldArm S e).dropUntil _ ((mem_oldArm_support S e _).mpr (A.foot_on e))

private theorem oldTail_isPath (A : LadderStarArms S b) (e : IncidentEdge b) :
    (A.oldTail e).IsPath := by
  classical
  unfold oldTail
  exact (oldArm_isPath S e).dropUntil _

private theorem oldTail_on (A : LadderStarArms S b) (e : IncidentEdge b) {x : V}
    (hx : x ∈ (A.oldTail e).support) : x ∈ (S.path e.val).support := by
  classical
  unfold oldTail at hx
  exact (mem_oldArm_support S e x).mp ((oldArm S e).support_dropUntil_subset_support _ hx)

private theorem oldTail_avoids_centre (A : LadderStarArms S b) (e : IncidentEdge b) :
    S.vertex b ∉ (A.oldTail e).support := by
  classical
  let p := oldArm S e
  let h : A.foot e ∈ p.support := (mem_oldArm_support S e _).mpr (A.foot_on e)
  intro hc
  change S.vertex b ∈ (p.dropUntil (A.foot e) h).support at hc
  have hp : ((p.takeUntil _ h).append (p.dropUntil _ h)).IsPath := by
    rw [Walk.take_spec]
    exact oldArm_isPath S e
  exact hp.ne_of_mem_support_of_append (A.foot_away e).symm
    (p.takeUntil _ h).start_mem_support hc rfl

private theorem append_of_one_contact {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  apply (Walk.isPath_append p q).mpr
  refine ⟨hp, hq.tail, ?_⟩
  intro x hx hxq
  have he := h x hx (List.mem_of_mem_tail hxq)
  have hn := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 (he ▸ hxq)

private theorem joined_isPath (A : LadderStarArms S b) (e : IncidentEdge b) :
    ((A.arm e).append (A.oldTail e)).IsPath := by
  apply append_of_one_contact (A.arm_path e) (A.oldTail_isPath e)
  intro x ha ht
  by_contra h
  exact A.arm_off e x ha h (segment_subset S e.val (A.oldTail_on e ht))

private def vertexMap (A : LadderStarArms S b) : LadderVertex ↪ V :=
  ⟨fun v => if v = b then A.centre else S.vertex v, by
    intro u v huv
    by_cases hu : u = b <;> by_cases hv : v = b
    · exact hu.trans hv.symm
    · have he : A.centre = S.vertex v := by simpa [hu, hv] using huv
      exact (A.centre_off (he.symm ▸ branch_mem_carrier S v)).elim
    · have he : S.vertex u = A.centre := by simpa [hu, hv] using huv
      exact (A.centre_off (he ▸ branch_mem_carrier S u)).elim
    · exact S.vertex.injective (by simpa [hu, hv] using huv)⟩

private theorem vertexMap_centre (A : LadderStarArms S b) : A.vertexMap b = A.centre := by
  change (if b = b then A.centre else S.vertex b) = A.centre
  exact ite_eq_left rfl

private theorem vertexMap_eq_original (A : LadderStarArms S b) {v : LadderVertex}
    (h : v ≠ b) : A.vertexMap v = S.vertex v := by
  change (if v = b then A.centre else S.vertex v) = S.vertex v
  exact ite_eq_right h

private noncomputable def newPath (A : LadderStarArms S b) (e : LadderEdge) :
    G.Walk (A.vertexMap e.start) (A.vertexMap e.finish) := by
  classical
  exact if h : e.incidentTo b then
    let p := (A.arm ⟨e, h⟩).append (A.oldTail ⟨e, h⟩)
    if h₀ : e.start = b then
      p.copy (by rw [h₀, A.vertexMap_centre]) (by
        have h₁ : e.finish ≠ b := fun he => LadderEdge.ends_ne e (h₀.trans he.symm)
        rw [A.vertexMap_eq_original h₁]
        simp [otherEndAt, h₀])
    else
      p.reverse.copy (by rw [A.vertexMap_eq_original h₀]; simp [otherEndAt, h₀])
        (by rw [← h.resolve_left (fun he => h₀ he.symm), A.vertexMap_centre])
  else (S.path e).copy
    (A.vertexMap_eq_original (fun he => h (Or.inl he.symm))).symm
    (A.vertexMap_eq_original (fun he => h (Or.inr he.symm))).symm

private theorem newPath_isPath (A : LadderStarArms S b) (e : LadderEdge) :
    (A.newPath e).IsPath := by
  unfold newPath
  split_ifs with h h₀
  · simpa only [Walk.isPath_def, Walk.support_copy] using (A.joined_isPath ⟨e, h⟩).support_nodup
  · simpa only [Walk.isPath_def, Walk.support_copy] using (A.joined_isPath ⟨e, h⟩).reverse.support_nodup
  · simpa only [Walk.isPath_def, Walk.support_copy] using (S.isPath e).support_nodup

private theorem newPath_support_incident (A : LadderStarArms S b) {e : LadderEdge}
    (h : e.incidentTo b) (x : V) : x ∈ (A.newPath e).support ↔
      x ∈ (A.arm ⟨e, h⟩).support ∨ x ∈ (A.oldTail ⟨e, h⟩).support := by
  unfold newPath
  rw [dite_eq_left h]
  split_ifs <;> simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
    Walk.mem_support_append_iff]

private theorem newPath_support_unchanged (A : LadderStarArms S b) {e : LadderEdge}
    (h : ¬ e.incidentTo b) (x : V) :
    x ∈ (A.newPath e).support ↔ x ∈ (S.path e).support := by
  unfold newPath
  rw [dite_eq_right h, Walk.support_copy]

private theorem newPath_verts (A : LadderStarArms S b) {e : LadderEdge} {x : V}
    (hx : x ∈ (A.newPath e).support) :
    (x ∈ (S.path e).support ∧ x ≠ S.vertex b) ∨
      ∃ h : e.incidentTo b, x ∈ (A.arm ⟨e, h⟩).support ∧ x ≠ A.foot ⟨e, h⟩ := by
  by_cases h : e.incidentTo b
  · rcases (A.newPath_support_incident h x).mp hx with ha | ht
    · by_cases he : x = A.foot ⟨e, h⟩
      · subst x
        exact Or.inl ⟨A.foot_on _, A.foot_away _⟩
      · exact Or.inr ⟨h, ha, he⟩
    · exact Or.inl ⟨A.oldTail_on _ ht, fun he => A.oldTail_avoids_centre _ (he ▸ ht)⟩
  · have hx' := (A.newPath_support_unchanged h x).mp hx
    refine Or.inl ⟨hx', ?_⟩
    intro he
    subst x
    exact S.avoidsBranches e _ hx'
      (fun he => h (Or.inl (S.vertex.injective he)))
      (fun he => h (Or.inr (S.vertex.injective he))) (mem_range_self b)

private theorem original_endpoint_ne (A : LadderStarArms S b) {v : LadderVertex} {x : V}
    (hb : x ≠ S.vertex b) (hx : x ≠ A.vertexMap v) : x ≠ S.vertex v := by
  intro he
  by_cases hv : v = b
  · exact hb (hv ▸ he)
  · exact hx ((A.vertexMap_eq_original hv).symm ▸ he)

private theorem centre_is_endpoint (A : LadderStarArms S b) {e : LadderEdge}
    (h : e.incidentTo b) : A.centre = A.vertexMap e.start ∨ A.centre = A.vertexMap e.finish := by
  rcases h with h | h
  · exact Or.inl (A.vertexMap_centre.symm.trans (congrArg A.vertexMap h))
  · exact Or.inr (A.vertexMap_centre.symm.trans (congrArg A.vertexMap h))

/-- Replace the three centre-to-foot prefixes by the supplied new arms. -/
@[no_expose] noncomputable def replace (A : LadderStarArms S b) : LadderSubdivision G where
  vertex := A.vertexMap
  path := A.newPath
  isPath := A.newPath_isPath
  avoidsBranches := by
    intro e x hx hs ht
    rintro ⟨v, rfl⟩
    rcases A.newPath_verts hx with ⟨hx, hne⟩ | ⟨hi, ha, hab⟩
    · by_cases hv : v = b
      · subst v
        exact A.centre_off (A.vertexMap_centre ▸ segment_subset S e hx)
      · exact S.avoidsBranches e _ hx
          (A.original_endpoint_ne hne hs) (A.original_endpoint_ne hne ht)
          ⟨v, (A.vertexMap_eq_original hv).symm⟩
    · by_cases hv : v = b
      · subst v
        exact (A.centre_is_endpoint hi).elim
          (fun h => hs (A.vertexMap_centre.trans h)) (fun h => ht (A.vertexMap_centre.trans h))
      · exact A.arm_off _ _ ha hab ((A.vertexMap_eq_original hv).symm ▸ branch_mem_carrier S v)
  privateInteriors := by
    intro e f hef x he hs ht hf hu hv
    rcases A.newPath_verts he with ⟨he, hne⟩ | ⟨hi, he, h₁⟩ <;>
      rcases A.newPath_verts hf with ⟨hf, hnf⟩ | ⟨hj, hf, h₂⟩
    · exact S.privateInteriors hef x he
        (A.original_endpoint_ne hne hs) (A.original_endpoint_ne hne ht) hf
        (A.original_endpoint_ne hnf hu) (A.original_endpoint_ne hnf hv)
    · exact A.arm_off _ _ hf h₂ (segment_subset S e he)
    · exact A.arm_off _ _ he h₁ (segment_subset S f hf)
    · have h := A.arms_meet (fun h => hef (congrArg Subtype.val h)) x he hf
      exact (A.centre_is_endpoint hi).elim (fun hc => hs (h.trans hc)) (fun hc => ht (h.trans hc))

theorem replace_vertex_centre (A : LadderStarArms S b) : A.replace.vertex b = A.centre := by
  change A.vertexMap b = A.centre
  exact A.vertexMap_centre

theorem replace_vertex_of_ne (A : LadderStarArms S b) {v : LadderVertex} (h : v ≠ b) :
    A.replace.vertex v = S.vertex v := by
  change A.vertexMap v = S.vertex v
  exact A.vertexMap_eq_original h

private theorem copy_toSubgraph {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).toSubgraph = p.toSubgraph := by
  cases hu
  cases hv
  rfl

theorem replace_unaffected (A : LadderStarArms S b) {e : LadderEdge} (h : ¬ e.incidentTo b) :
    (A.replace.path e).toSubgraph = (S.path e).toSubgraph := by
  change (A.newPath e).toSubgraph = (S.path e).toSubgraph
  unfold newPath
  rw [dite_eq_right h]
  exact copy_toSubgraph _ _ _

theorem replace_segmentVerts (A : LadderStarArms S b) {e : LadderEdge} (h : ¬ e.incidentTo b) :
    segmentVerts A.replace e = segmentVerts S e := by
  ext x
  change x ∈ (A.newPath e).support ↔ x ∈ (S.path e).support
  exact A.newPath_support_unchanged h x

theorem replace_path_verts (A : LadderStarArms S b) {e : LadderEdge} {x : V}
    (hx : x ∈ (A.replace.path e).support) :
    (x ∈ (S.path e).support ∧ x ≠ S.vertex b) ∨
      ∃ h : e.incidentTo b, x ∈ (A.arm ⟨e, h⟩).support ∧ x ≠ A.foot ⟨e, h⟩ := by
  exact A.newPath_verts hx

theorem replace_carrier_subset (A : LadderStarArms S b) :
    A.replace.carrier.verts ⊆ S.carrier.verts ∪ {x | ∃ e, x ∈ (A.arm e).support} := by
  intro x hx
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup, mem_iUnion] at hx
  obtain ⟨e, h⟩ := hx
  rw [Walk.mem_verts_toSubgraph] at h
  change x ∈ (A.newPath e).support at h
  rcases A.newPath_verts h with ⟨h, _⟩ | ⟨hi, h, _⟩
  · exact Or.inl (segment_subset S e h)
  · exact Or.inr ⟨⟨e, hi⟩, h⟩

end LadderStarArms

end Paper2.ExtNT2016
