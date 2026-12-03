module

public import Paper2.ExtNT2016.StarReplacement
import Paper2.ExtNT2016.CoreTripod

/-! A star replacement can reuse vertices of the old inner prefixes.
Compatibility is expressed against the retained outer tails and all
segments outside the star. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- The inner paths of a new tripod and the outer tails that they
must preserve. An old branch label different from `b` keeps its
original image. -/
structure CompatibleLadderStar (S : LadderSubdivision G) (b : LadderVertex) where
  centre : V
  centre_ne_fixed : ∀ v, v ≠ b → centre ≠ S.vertex v
  centre_off_unchanged : ∀ e, ¬ e.incidentTo b → centre ∉ (S.path e).support
  foot : IncidentEdge b → V
  arm : ∀ e, G.Walk centre (foot e)
  tail : ∀ e, G.Walk (foot e) (S.vertex (otherEndAt b e.val))
  arm_path : ∀ e, (arm e).IsPath
  tail_path : ∀ e, (tail e).IsPath
  tail_on : ∀ e, {x | x ∈ (tail e).support} ⊆ segmentVerts S e.val
  tails_disjoint : Pairwise (fun e f => Disjoint {x | x ∈ (tail e).support} {x | x ∈ (tail f).support})
  arm_meets_own_tail : ∀ e x, x ∈ (arm e).support → x ∈ (tail e).support → x = foot e
  arm_meets_other_tail : ∀ ⦃e f⦄, e ≠ f → ∀ x,
    x ∈ (arm e).support → x ∈ (tail f).support → x = centre
  arm_meets_unchanged : ∀ e f, ¬ f.incidentTo b → ∀ x,
    x ∈ (arm e).support → x ∈ (S.path f).support → x = foot e
  arm_avoids_fixed : ∀ e v, v ≠ b → S.vertex v ≠ foot e → S.vertex v ∉ (arm e).support
  arms_meet : ∀ ⦃e f⦄, e ≠ f → ∀ x, x ∈ (arm e).support → x ∈ (arm f).support → x = centre

namespace CompatibleLadderStar

variable {S : LadderSubdivision G} {b : LadderVertex}

private def vertexMap (A : CompatibleLadderStar S b) : LadderVertex ↪ V :=
  ⟨fun v => if v = b then A.centre else S.vertex v, by
    intro u v h
    by_cases hu : u = b <;> by_cases hv : v = b
    · exact hu.trans hv.symm
    · exact (A.centre_ne_fixed v hv (by simpa [hu, hv] using h)).elim
    · exact (A.centre_ne_fixed u hu (by simpa [hu, hv] using h.symm)).elim
    · exact S.vertex.injective (by simpa [hu, hv] using h)⟩

private theorem vertex_centre (A : CompatibleLadderStar S b) : A.vertexMap b = A.centre := by
  change (if b = b then A.centre else S.vertex b) = A.centre
  exact ite_eq_left rfl

private theorem vertex_fixed (A : CompatibleLadderStar S b) {v : LadderVertex} (h : v ≠ b) :
    A.vertexMap v = S.vertex v := by
  change (if v = b then A.centre else S.vertex v) = S.vertex v
  exact ite_eq_right h

private theorem joined_isPath (A : CompatibleLadderStar S b) (e : IncidentEdge b) :
    ((A.arm e).append (A.tail e)).IsPath := by
  let p := A.arm e
  let q := A.tail e
  apply (Walk.isPath_append p q).mpr
  refine ⟨A.arm_path e, (A.tail_path e).tail, ?_⟩
  intro x hx hxq
  have he := A.arm_meets_own_tail e x hx (List.mem_of_mem_tail hxq)
  have hn := (A.tail_path e).support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 (he ▸ hxq)

private noncomputable def newPath (A : CompatibleLadderStar S b) (e : LadderEdge) :
    G.Walk (A.vertexMap e.start) (A.vertexMap e.finish) := by
  classical
  exact if h : e.incidentTo b then
    let p := (A.arm ⟨e, h⟩).append (A.tail ⟨e, h⟩)
    if h₀ : e.start = b then
      p.copy (by rw [h₀, A.vertex_centre]) (by
        have h₁ : e.finish ≠ b := fun he => LadderEdge.ends_ne e (h₀.trans he.symm)
        rw [A.vertex_fixed h₁]
        simp [otherEndAt, h₀])
    else
      p.reverse.copy (by rw [A.vertex_fixed h₀]; simp [otherEndAt, h₀])
        (by rw [← h.resolve_left (fun he => h₀ he.symm), A.vertex_centre])
  else (S.path e).copy
    (A.vertex_fixed (fun he => h (Or.inl he.symm))).symm
    (A.vertex_fixed (fun he => h (Or.inr he.symm))).symm

private theorem newPath_isPath (A : CompatibleLadderStar S b) (e : LadderEdge) :
    (A.newPath e).IsPath := by
  unfold newPath
  split_ifs with h h₀
  · simpa only [Walk.isPath_def, Walk.support_copy] using (A.joined_isPath ⟨e, h⟩).support_nodup
  · simpa only [Walk.isPath_def, Walk.support_copy] using (A.joined_isPath ⟨e, h⟩).reverse.support_nodup
  · simpa only [Walk.isPath_def, Walk.support_copy] using (S.isPath e).support_nodup

private noncomputable def oldPart (A : CompatibleLadderStar S b) (e : LadderEdge) : Set V := by
  classical
  exact if h : e.incidentTo b then {x | x ∈ (A.tail ⟨e, h⟩).support} else segmentVerts S e

private theorem oldPart_original (A : CompatibleLadderStar S b) {e : LadderEdge} {x : V}
    (hx : x ∈ A.oldPart e) : x ∈ (S.path e).support := by
  by_cases h : e.incidentTo b
  · rw [oldPart, dite_eq_left h] at hx
    exact A.tail_on _ hx
  · rw [oldPart, dite_eq_right h] at hx
    exact hx

private theorem old_endpoint_ne (A : CompatibleLadderStar S b) {u : LadderVertex} {x : V}
    (hx : x ≠ A.vertexMap u) (hb : x ≠ S.vertex b) : x ≠ S.vertex u := by
  intro he
  by_cases hu : u = b
  · exact hb (hu ▸ he)
  · exact hx ((A.vertex_fixed hu).symm ▸ he)

private theorem centre_is_endpoint (A : CompatibleLadderStar S b) {e : LadderEdge}
    (h : e.incidentTo b) : A.centre = A.vertexMap e.start ∨ A.centre = A.vertexMap e.finish := by
  rcases h with h | h
  · exact Or.inl (A.vertex_centre.symm.trans (congrArg A.vertexMap h))
  · exact Or.inr (A.vertex_centre.symm.trans (congrArg A.vertexMap h))

private theorem newPath_verts (A : CompatibleLadderStar S b) {e : LadderEdge} {x : V}
    (hx : x ∈ (A.newPath e).support) :
    x ∈ A.oldPart e ∨ ∃ h : e.incidentTo b, x ∈ (A.arm ⟨e, h⟩).support := by
  by_cases h : e.incidentTo b
  · unfold newPath at hx
    rw [dite_eq_left h] at hx
    split_ifs at hx <;> simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
      Walk.mem_support_append_iff] at hx
    all_goals
      rcases hx with ha | ht
      · exact Or.inr ⟨h, ha⟩
      · rw [oldPart, dite_eq_left h]
        exact Or.inl ht
  · unfold newPath at hx
    rw [dite_eq_right h, Walk.support_copy] at hx
    rw [oldPart, dite_eq_right h]
    exact Or.inl hx

private theorem arm_oldPart_interiors_disjoint (A : CompatibleLadderStar S b)
    {e f : LadderEdge} (hef : e ≠ f) (he : e.incidentTo b) {x : V}
    (hx : x ∈ (A.arm ⟨e, he⟩).support) (hy : x ∈ A.oldPart f)
    (hs : x ≠ A.vertexMap e.start) (ht : x ≠ A.vertexMap e.finish)
    (hu : x ≠ A.vertexMap f.start) (hv : x ≠ A.vertexMap f.finish) : False := by
  by_cases hf : f.incidentTo b
  · rw [oldPart, dite_eq_left hf] at hy
    have hc := A.arm_meets_other_tail (fun h => hef (congrArg Subtype.val h)) x hx hy
    exact (A.centre_is_endpoint he).elim (fun h => hs (hc.trans h)) (fun h => ht (hc.trans h))
  · have hy := A.oldPart_original hy
    have hne : x ≠ S.vertex b := fun he => hf ((branch_on_edge S b f).mp (he ▸ hy))
    have heq := A.arm_meets_unchanged ⟨e, he⟩ f hf x hx hy
    have hTail : x ∈ (A.tail ⟨e, he⟩).support := heq.symm ▸ (A.tail ⟨e, he⟩).start_mem_support
    exact S.privateInteriors hef x (A.tail_on _ hTail)
      (A.old_endpoint_ne hs hne) (A.old_endpoint_ne ht hne)
      hy (A.old_endpoint_ne hu hne) (A.old_endpoint_ne hv hne)

/-- Replace the star while allowing the inner tripod to use discarded
parts of the original incident segments. -/
@[no_expose] noncomputable def replace (A : CompatibleLadderStar S b) : LadderSubdivision G where
  vertex := A.vertexMap
  path := A.newPath
  isPath := A.newPath_isPath
  avoidsBranches := by
    intro e x hx hs ht
    rintro ⟨v, rfl⟩
    by_cases hv : v = b
    · subst v
      by_cases he : e.incidentTo b
      · exact (A.centre_is_endpoint he).elim
          (fun h => hs (A.vertex_centre.trans h)) (fun h => ht (A.vertex_centre.trans h))
      · rcases A.newPath_verts hx with ho | ⟨he', _⟩
        · exact A.centre_off_unchanged e he (A.vertex_centre ▸ A.oldPart_original ho)
        · exact he he'
    · have heq := A.vertex_fixed hv
      have hne : A.vertexMap v ≠ S.vertex b := fun h => hv (S.vertex.injective (heq.symm.trans h))
      have elim_old (ho : A.vertexMap v ∈ (S.path e).support) : False :=
        S.avoidsBranches e _ ho (A.old_endpoint_ne hs hne) (A.old_endpoint_ne ht hne)
          ⟨v, heq.symm⟩
      rcases A.newPath_verts hx with hOld | ⟨he, ha⟩
      · exact elim_old (A.oldPart_original hOld)
      · by_cases hfoot : A.vertexMap v = A.foot ⟨e, he⟩
        · have ht : A.vertexMap v ∈ (A.tail ⟨e, he⟩).support :=
            hfoot.symm ▸ (A.tail ⟨e, he⟩).start_mem_support
          exact elim_old (A.tail_on _ ht)
        · exact A.arm_avoids_fixed _ v hv (fun h => hfoot (heq.trans h)) (heq ▸ ha)
  privateInteriors := by
    intro e f hef x he hs ht hf hu hv
    rcases A.newPath_verts he with he | ⟨he', he⟩ <;>
      rcases A.newPath_verts hf with hf | ⟨hf', hf⟩
    · by_cases hx : x = S.vertex b
      · have heb : e.incidentTo b := (branch_on_edge S b e).mp (hx ▸ A.oldPart_original he)
        have hfb : f.incidentTo b := (branch_on_edge S b f).mp (hx ▸ A.oldPart_original hf)
        rw [oldPart, dite_eq_left heb] at he
        rw [oldPart, dite_eq_left hfb] at hf
        exact Set.disjoint_left.mp (A.tails_disjoint
          (show (⟨e, heb⟩ : IncidentEdge b) ≠ ⟨f, hfb⟩ from fun h => hef (congrArg Subtype.val h))) he hf
      · exact S.privateInteriors hef x (A.oldPart_original he)
          (A.old_endpoint_ne hs hx) (A.old_endpoint_ne ht hx)
          (A.oldPart_original hf) (A.old_endpoint_ne hu hx) (A.old_endpoint_ne hv hx)
    · exact A.arm_oldPart_interiors_disjoint hef.symm hf' hf he hu hv hs ht
    · exact A.arm_oldPart_interiors_disjoint hef he' he hf hs ht hu hv
    · have h := A.arms_meet (fun h => hef (congrArg Subtype.val h)) x he hf
      exact (A.centre_is_endpoint he').elim (fun hc => hs (h.trans hc)) (fun hc => ht (h.trans hc))

theorem replace_vertex_centre (A : CompatibleLadderStar S b) : A.replace.vertex b = A.centre := by
  change A.vertexMap b = A.centre
  exact A.vertex_centre

theorem replace_vertex_of_ne (A : CompatibleLadderStar S b) {v : LadderVertex} (h : v ≠ b) :
    A.replace.vertex v = S.vertex v := by
  change A.vertexMap v = S.vertex v
  exact A.vertex_fixed h

theorem replace_segmentVerts (A : CompatibleLadderStar S b) {e : LadderEdge} (h : ¬ e.incidentTo b) :
    segmentVerts A.replace e = segmentVerts S e := by
  ext x
  change x ∈ (A.newPath e).support ↔ x ∈ (S.path e).support
  unfold newPath
  rw [dite_eq_right h, Walk.support_copy]

theorem replace_carrier_subset (A : CompatibleLadderStar S b) :
    A.replace.carrier.verts ⊆ S.carrier.verts ∪ {x | ∃ e, x ∈ (A.arm e).support} := by
  intro x hx
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup, mem_iUnion] at hx
  obtain ⟨e, he⟩ := hx
  rw [Walk.mem_verts_toSubgraph] at he
  change x ∈ (A.newPath e).support at he
  rcases A.newPath_verts he with h | ⟨he, h⟩
  · exact Or.inl (segment_subset S e (A.oldPart_original h))
  · exact Or.inr ⟨⟨e, he⟩, h⟩

theorem replace_mem_incident (A : CompatibleLadderStar S b) (e : IncidentEdge b) (x : V) :
    x ∈ segmentVerts A.replace e.val ↔ x ∈ (A.arm e).support ∨ x ∈ (A.tail e).support := by
  change x ∈ (A.newPath e.val).support ↔ _
  unfold newPath
  rw [dite_eq_left e.property]
  split_ifs <;> simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse,
    Walk.mem_support_append_iff]

end CompatibleLadderStar

/-- A connected core disjoint from the retained parts supplies a
compatible inner tripod through its three prescribed feet. -/
theorem exists_compatibleStar_of_core {S : LadderSubdivision G} {b : LadderVertex}
    [Finite (IncidentEdge b)] (hcard : Nat.card (IncidentEdge b) ≤ 3)
    (D : Set V) (hD : (G.induce D).Connected) (foot : IncidentEdge b ↪ V)
    (tail : ∀ e, G.Walk (foot e) (S.vertex (otherEndAt b e.val)))
    (hpath : ∀ e, (tail e).IsPath)
    (hon : ∀ e, {x | x ∈ (tail e).support} ⊆ segmentVerts S e.val)
    (htails : Pairwise (fun e f => Disjoint {x | x ∈ (tail e).support} {x | x ∈ (tail f).support}))
    (hoffTail : ∀ e, Disjoint D {x | x ∈ (tail e).support})
    (hoffOther : ∀ e, ¬ e.incidentTo b → Disjoint D (segmentVerts S e))
    (hoffFixed : ∀ v, v ≠ b → S.vertex v ∉ D)
    (hattach : ∀ e, ∃ x ∈ D, G.Adj x (foot e)) :
    ∃ A : CompatibleLadderStar S b, A.foot = foot ∧ A.centre ∈ D ∧
      (∀ e, (A.tail e).toSubgraph = (tail e).toSubgraph) ∧
      ∀ e x, x ∈ (A.arm e).support → x ∈ D ∨ x = foot e := by
  have hout (e : IncidentEdge b) : foot e ∉ D :=
    fun h => Set.disjoint_left.mp (hoffTail e) h (tail e).start_mem_support
  obtain ⟨z, hz, arm, harm, hmeet⟩ := exists_core_tripod D hD hcard foot hout hattach
  have hfootTail {e f : IncidentEdge b} (hne : e ≠ f) :
      foot e ∉ (tail f).support := by
    exact Set.disjoint_left.mp (htails hne) (tail e).start_mem_support
  let A : CompatibleLadderStar S b :=
    { centre := z
      centre_ne_fixed := fun v hv h => hoffFixed v hv (h ▸ hz)
      centre_off_unchanged := fun e he h => Set.disjoint_left.mp (hoffOther e he) hz h
      foot := foot
      arm := arm
      tail := tail
      arm_path := fun e => (harm e).1
      tail_path := hpath
      tail_on := hon
      tails_disjoint := htails
      arm_meets_own_tail := fun e x hx ht =>
        ((harm e).2 x hx).resolve_left (fun hd => Set.disjoint_left.mp (hoffTail e) hd ht)
      arm_meets_other_tail := by
        intro e f hne x hx ht
        rcases (harm e).2 x hx with hd | rfl
        · exact (Set.disjoint_left.mp (hoffTail f) hd ht).elim
        · exact (hfootTail hne ht).elim
      arm_meets_unchanged := fun e f hf x hx ht =>
        ((harm e).2 x hx).resolve_left (fun hd => Set.disjoint_left.mp (hoffOther f hf) hd ht)
      arm_avoids_fixed := fun e v hv hne h =>
        ((harm e).2 _ h).elim (hoffFixed v hv) hne
      arms_meet := by
        intro e f hne x hx hy
        exact hmeet e f hne x hx hy }
  exact ⟨A, rfl, hz, fun _ => rfl, fun e => (harm e).2⟩

end Paper2.ExtNT2016
