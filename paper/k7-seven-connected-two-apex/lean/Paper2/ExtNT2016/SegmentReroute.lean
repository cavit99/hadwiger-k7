module

public import Paper2.ExtNT2016.Rigidity
public import Paper2.ExtNT2016.CrossLift
import Paper2.HandoffTunnel

/-! The support effect of replacing the span of a ladder segment
by an exterior path. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

/-- A bypass of a specified interval of a ladder segment. -/
structure SegmentBypass (S : LadderSubdivision G) (Z : Set V) (e : LadderEdge) (a b : V) where
  before : G.Walk (S.vertex e.start) a
  middle : G.Walk a b
  after : G.Walk b (S.vertex e.finish)
  bypass : G.Walk a b
  old_eq : S.path e = (before.append middle).append after
  distinct : a ≠ b
  path : bypass.IsPath
  exterior : walkInterior bypass ⊆ (S.carrier.verts ∪ Z)ᶜ

namespace SegmentBypass

variable {S : LadderSubdivision G} {Z : Set V} {e : LadderEdge} {a b : V}

def replacement (R : SegmentBypass S Z e a b) :
    G.Walk (S.vertex e.start) (S.vertex e.finish) :=
  (R.before.append R.bypass).append R.after

theorem old_ends_on_segment (R : SegmentBypass S Z e a b) :
    a ∈ segmentVerts S e ∧ b ∈ segmentVerts S e := by
  change a ∈ (S.path e).support ∧ b ∈ (S.path e).support
  rw [R.old_eq]
  exact ⟨(Walk.mem_support_append_iff _ _).mpr (Or.inl
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl R.before.end_mem_support))),
    (Walk.mem_support_append_iff _ _).mpr (Or.inr R.after.start_mem_support)⟩

private theorem before_on (R : SegmentBypass S Z e a b) :
    ∀ x ∈ R.before.support, x ∈ segmentVerts S e := by
  intro x hx
  change x ∈ (S.path e).support
  rw [R.old_eq]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl
    ((Walk.mem_support_append_iff _ _).mpr (Or.inl hx)))

private theorem after_on (R : SegmentBypass S Z e a b) :
    ∀ x ∈ R.after.support, x ∈ segmentVerts S e := by
  intro x hx
  change x ∈ (S.path e).support
  rw [R.old_eq]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx)

theorem replacement_isPath (R : SegmentBypass S Z e a b) : R.replacement.IsPath := by
  have hp := R.old_eq ▸ S.isPath e
  have hd (x : V) (h₁ : x ∈ R.before.support) (h₂ : x ∈ R.after.support) : False := by
    by_cases he : x = b
    · subst x
      exact (hp.of_append_left.ne_of_mem_support_of_append R.distinct.symm h₁
        R.middle.end_mem_support) rfl
    · exact (hp.ne_of_mem_support_of_append he
        ((Walk.mem_support_append_iff _ _).mpr (Or.inl h₁)) h₂) rfl
  refine Handoff.archRail_isPath hp.of_append_left.of_append_left R.path hp.of_append_right ?_ ?_ hd
  · intro x hx hb
    by_contra hxa
    have hxb : x ≠ b := fun he => hd x hx (he ▸ R.after.start_mem_support)
    exact R.exterior ⟨hb, hxa, hxb⟩ (Or.inl (segment_subset S e (R.before_on x hx)))
  · intro x hb hx
    by_contra hxb
    have hxa : x ≠ a := fun he => hd x (he ▸ R.before.end_mem_support) hx
    exact R.exterior ⟨hb, hxa, hxb⟩ (Or.inl (segment_subset S e (R.after_on x hx)))

theorem replacement_subset (R : SegmentBypass S Z e a b) :
    {x | x ∈ R.replacement.support} ⊆ segmentVerts S e ∪ walkInterior R.bypass := by
  intro x hx
  change x ∈ ((R.before.append R.bypass).append R.after).support at hx
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl (R.before_on x hx)
  · by_cases ha : x = a
    · exact Or.inl (ha.symm ▸ R.old_ends_on_segment.1)
    · by_cases hb : x = b
      · exact Or.inl (hb.symm ▸ R.old_ends_on_segment.2)
      · exact Or.inr ⟨hx, ha, hb⟩
  · exact Or.inl (R.after_on x hx)

private theorem support_eq_of_graph_eq {u v x y : V} {p : G.Walk u v} {q : G.Walk x y}
    (h : p.toSubgraph = q.toSubgraph) : {a | a ∈ p.support} = {a | a ∈ q.support} := by
  rw [← p.verts_toSubgraph, ← q.verts_toSubgraph, h]

private theorem segment_of_carrier {T : LadderSubdivision G} {x : V} (hx : x ∈ T.carrier.verts) :
    ∃ f, x ∈ segmentVerts T f := by
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup, mem_iUnion] at hx
  obtain ⟨f, hf⟩ := hx
  exact ⟨f, (T.path f).mem_verts_toSubgraph.mp hf⟩

/-- The rerouting preserves the branch labels and every other
segment, and exposes the interior of the replaced interval. -/
theorem exists_rerouted_ladder (R : SegmentBypass S Z e a b) :
    ∃ T : LadderSubdivision G, T.vertex = S.vertex ∧
      (∀ f ≠ e, segmentVerts T f = segmentVerts S f) ∧
      segmentVerts T e = {x | x ∈ R.replacement.support} ∧
      T.carrier.verts ⊆ S.carrier.verts ∪ walkInterior R.bypass ∧
      walkInterior R.middle ⊆ T.carrier.vertsᶜ := by
  let C := walkInterior R.bypass
  have hC : C ⊆ S.carrier.vertsᶜ := fun _ hx hc => R.exterior hx (Or.inl hc)
  obtain ⟨T, hv, hone, htwo⟩ := exists_ladder_with_replacement S e R.replacement
    R.replacement_isPath hC R.replacement_subset
  have ho (f : LadderEdge) (hf : f ≠ e) : segmentVerts T f = segmentVerts S f :=
    support_eq_of_graph_eq (hone f hf)
  have hn : segmentVerts T e = {x | x ∈ R.replacement.support} := support_eq_of_graph_eq htwo
  refine ⟨T, hv, ho, hn, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf⟩ := segment_of_carrier hx
    by_cases he : f = e
    · subst f
      rw [hn] at hf
      exact (R.replacement_subset hf).imp_left (fun h => segment_subset S e h)
    · rw [ho f he] at hf
      exact Or.inl (segment_subset S f hf)
  · rintro x ⟨hx, hxa, hxb⟩ hxT
    have hmiddle : x ∈ (R.before.append R.middle).support :=
      (Walk.mem_support_append_iff _ _).mpr (Or.inr hx)
    have hxS : x ∈ segmentVerts S e := by
      change x ∈ (S.path e).support
      rw [R.old_eq]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inl hmiddle)
    have hp := R.old_eq ▸ S.isPath e
    have hn₁ : x ∉ R.before.support := fun he =>
      (hp.of_append_left.ne_of_mem_support_of_append hxa he hx) rfl
    have hn₂ : x ∉ R.after.support := fun he =>
      (hp.ne_of_mem_support_of_append hxb hmiddle he) rfl
    have hn₃ : x ∉ R.bypass.support := fun he =>
      R.exterior ⟨he, hxa, hxb⟩ (Or.inl (segment_subset S e hxS))
    obtain ⟨f, hf⟩ := segment_of_carrier hxT
    by_cases he : f = e
    · subst f
      rw [hn] at hf
      change x ∈ ((R.before.append R.bypass).append R.after).support at hf
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hf
      exact (hf.resolve_right hn₂).elim hn₁ hn₃
    · have hbranch := S.avoidsBranches e x hxS
        (fun h => hn₁ (h ▸ R.before.start_mem_support))
        (fun h => hn₂ (h ▸ R.after.end_mem_support))
      exact S.privateInteriors (fun h => he h.symm) x hxS
        (fun h => hbranch ⟨e.start, h.symm⟩) (fun h => hbranch ⟨e.finish, h.symm⟩)
        ((Set.ext_iff.mp (ho f he) x).mp hf)
        (fun h => hbranch ⟨f.start, h.symm⟩) (fun h => hbranch ⟨f.finish, h.symm⟩)

end SegmentBypass

private theorem append_contacts_copy {u x y v : V} (p : G.Walk u x) (q : G.Walk x v) (h : x = y) :
    (p.copy rfl h).append (q.copy h rfl) = p.append q := by
  cases h
  rfl

/-- An exterior path between two ordered positions of a segment
replaces their span and leaves each strictly intermediate vertex
in the retired interior. -/
theorem exists_segmentBypass_at_indices {S : LadderSubdivision G} {Z : Set V} (e : LadderEdge)
    {l r : ℕ} (hlr : l < r) (hr : r ≤ (S.path e).length)
    (Q : G.Walk ((S.path e).getVert l) ((S.path e).getVert r))
    (hQ : Q.IsPath) (hOff : walkInterior Q ⊆ (S.carrier.verts ∪ Z)ᶜ) :
    ∃ R : SegmentBypass S Z e ((S.path e).getVert l) ((S.path e).getVert r),
      R.bypass = Q ∧ ∀ k, l < k → k < r → (S.path e).getVert k ∈ walkInterior R.middle := by
  let p := S.path e
  let q := p.take r
  have h : q.getVert l = p.getVert l := by
    change (p.take r).getVert l = p.getVert l
    rw [Walk.take_getVert, min_eq_right hlr.le]
  let before := (q.take l).copy rfl h
  let middle := (q.drop l).copy h rfl
  let after := p.drop r
  have hOld : S.path e = (before.append middle).append after := by
    dsimp only [before, middle, after]
    rw [append_contacts_copy, Walk.append_take_drop_eq, Walk.append_take_drop_eq]
  have hne : p.getVert l ≠ p.getVert r :=
    fun he => hlr.ne ((S.isPath e).getVert_injOn (show l ≤ p.length from hlr.le.trans hr) hr he)
  refine ⟨⟨before, middle, after, Q, hOld, hne, hQ, hOff⟩, rfl, fun k h₁ h₂ => ⟨?_, ?_, ?_⟩⟩
  · change p.getVert k ∈ ((p.take r).drop l |>.copy h rfl).support
    rw [Walk.support_copy]
    simpa only [Walk.drop_getVert, Nat.add_sub_of_le h₁.le, Walk.take_getVert, min_eq_right h₂.le]
      using ((p.take r).drop l).getVert_mem_support (k - l)
  · exact fun he => h₁.ne (((S.isPath e).getVert_injOn
      (show k ≤ p.length from h₂.le.trans hr) (show l ≤ p.length from hlr.le.trans hr) he).symm)
  · exact fun he => h₂.ne ((S.isPath e).getVert_injOn (show k ≤ p.length from h₂.le.trans hr) hr he)

end Paper2.ExtNT2016
