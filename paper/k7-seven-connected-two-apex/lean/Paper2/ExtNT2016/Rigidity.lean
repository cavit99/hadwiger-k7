module

public import Paper2.ExtNT2016.SafeReroute

/-! The rigid-edge potential for proper I-rerouting in Norin–Thomas
(3.1). A rigid bridge which loses an attachment joins the exterior
component containing the retired interval. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

def segmentVerts (S : LadderSubdivision G) (e : LadderEdge) : Set V :=
  {x | x ∈ (S.path e).support}

theorem mem_segment_of_carrier {S : LadderSubdivision G} {x : V}
    (hx : x ∈ S.carrier.verts) : ∃ e, x ∈ segmentVerts S e := by
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup] at hx
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
  exact ⟨e, (S.path e).mem_verts_toSubgraph.mp he⟩

private theorem edge_eq_of_matching_ends {e f : LadderEdge}
    (h : (e.start = f.start ∧ e.finish = f.finish) ∨
      (e.start = f.finish ∧ e.finish = f.start)) : e = f := by
  cases e with
  | rim s i =>
    cases f with
    | rim t j =>
      rcases h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
      · have ht : s = t := congrArg Prod.fst h₁
        have hij : i = j := congrArg Prod.snd h₁
        exact congrArg₂ LadderEdge.rim ht hij
      · have hij : i = j + 1 := congrArg Prod.snd h₁
        have hji : i + 1 = j := congrArg Prod.snd h₂
        have hn := congrArg Fin.val hij
        have hm := congrArg Fin.val hji
        simp only [Fin.val_add, Fin.val_one] at hn hm
        have := i.isLt
        have := j.isLt
        omega
    | rung j =>
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ((by decide : (0 : Fin 2) ≠ 1)
          ((congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst h₂))).elim
      · exact ((by decide : (1 : Fin 2) ≠ 0)
          ((congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst h₂))).elim
  | rung i =>
    cases f with
    | rim t j =>
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      all_goals
        exact ((by decide : (0 : Fin 2) ≠ 1)
          ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm)).elim
    | rung j =>
      rcases h with ⟨h₁, _⟩ | ⟨h₁, _⟩
      · exact congrArg LadderEdge.rung (congrArg Prod.snd h₁)
      · exact ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h₁)).elim

theorem end_of_common_segments (S : LadderSubdivision G) {e f : LadderEdge}
    (hne : e ≠ f) {x : V} (he : x ∈ segmentVerts S e) (hf : x ∈ segmentVerts S f) :
    x = S.vertex e.start ∨ x = S.vertex e.finish := by
  by_contra! nz
  have noBranch := S.avoidsBranches e _ he nz.1 nz.2
  exact S.privateInteriors hne _ he nz.1 nz.2 hf
    (fun h => noBranch ⟨f.start, h.symm⟩) (fun h => noBranch ⟨f.finish, h.symm⟩)

/-- Distinct segments share at most one vertex. -/
theorem segment_eq_of_two_common (S : LadderSubdivision G) {e f : LadderEdge} {x y : V}
    (hne : x ≠ y) (hx : x ∈ segmentVerts S e) (hy : y ∈ segmentVerts S e)
    (hx' : x ∈ segmentVerts S f) (hy' : y ∈ segmentVerts S f) : e = f := by
  by_contra hef
  have hEnd {z : V} (he : z ∈ segmentVerts S e) (hf : z ∈ segmentVerts S f) :
      (z = S.vertex e.start ∨ z = S.vertex e.finish) ∧
        (z = S.vertex f.start ∨ z = S.vertex f.finish) :=
    ⟨end_of_common_segments S hef he hf, end_of_common_segments S (Ne.symm hef) hf he⟩
  obtain ⟨hxe, hxf⟩ := hEnd hx hx'
  obtain ⟨hye, hyf⟩ := hEnd hy hy'
  apply hef
  rcases hxe with hxe | hxe <;> rcases hye with hye | hye
  · exact (hne (hxe.trans hye.symm)).elim
  · rcases hxf with hxf | hxf <;> rcases hyf with hyf | hyf
    · exact (hne (hxf.trans hyf.symm)).elim
    · exact edge_eq_of_matching_ends (Or.inl ⟨S.vertex.injective (hxe.symm.trans hxf),
        S.vertex.injective (hye.symm.trans hyf)⟩)
    · exact edge_eq_of_matching_ends (Or.inr ⟨S.vertex.injective (hxe.symm.trans hxf),
        S.vertex.injective (hye.symm.trans hyf)⟩)
    · exact (hne (hxf.trans hyf.symm)).elim
  · rcases hxf with hxf | hxf <;> rcases hyf with hyf | hyf
    · exact (hne (hxf.trans hyf.symm)).elim
    · exact edge_eq_of_matching_ends (Or.inr ⟨S.vertex.injective (hye.symm.trans hyf),
        S.vertex.injective (hxe.symm.trans hxf)⟩)
    · exact edge_eq_of_matching_ends (Or.inl ⟨S.vertex.injective (hye.symm.trans hyf),
        S.vertex.injective (hxe.symm.trans hxf)⟩)
    · exact (hne (hxf.trans hyf.symm)).elim
  · exact (hne (hxe.trans hye.symm)).elim

def componentFeet (S : LadderSubdivision G) (D : Set V) : Set V :=
  S.carrier.verts ∩ {x | ∃ y ∈ D, G.Adj x y}

def RigidFeet (S : LadderSubdivision G) (A : Set V) : Prop :=
  ∀ e, ∃ x ∈ A, x ∉ segmentVerts S e

def RigidChord (S : LadderSubdivision G) (u v : V) : Prop :=
  u ∈ S.carrier.verts ∧ v ∈ S.carrier.verts ∧
    ¬ S.carrier.Adj u v ∧ RigidFeet S {u, v}

private theorem rigidChord_symm {S : LadderSubdivision G} {u v : V}
    (h : RigidChord S u v) : RigidChord S v u :=
  ⟨h.2.1, h.1, fun hu => h.2.2.1 hu.symm, by
    simpa only [pair_comm] using h.2.2.2⟩

/-- Edges carried by rigid bridges after the vertices in `Z` are
deleted. The graph on the ambient vertex type keeps deleted vertices
isolated. -/
def rigidGraph (S : LadderSubdivision G) (Z : Set V) : SimpleGraph V where
  Adj u v := u ∉ Z ∧ v ∉ Z ∧
    (∃ C : ExteriorComponent G (S.carrier.verts ∪ Z),
      RigidFeet S (componentFeet S (componentVerts C)) ∧ (componentBridge C).Adj u v) ∨
    (u ∉ Z ∧ v ∉ Z ∧ G.Adj u v ∧ RigidChord S u v)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, C, hC, hE⟩ | ⟨hu, hv, hE, hC⟩
    · exact Or.inl ⟨hv, hu, C, hC, hE.symm⟩
    · exact Or.inr ⟨hv, hu, hE.symm, rigidChord_symm hC⟩⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨_, _, C, _, hE⟩ | ⟨_, _, hE, _⟩
    · exact G.irrefl ((componentBridge C).adj_sub hE)
    · exact G.irrefl hE⟩

theorem rigidGraph_le (S : LadderSubdivision G) (Z : Set V) : rigidGraph S Z ≤ G := by
  rintro u v (⟨_, _, C, _, hE⟩ | ⟨_, _, hE, _⟩)
  · exact (componentBridge C).adj_sub hE
  · exact hE

private theorem rigidGraph_avoids_carrier {S : LadderSubdivision G} {Z : Set V} {u v : V}
    (h : (rigidGraph S Z).Adj u v) : ¬ S.carrier.Adj u v := by
  intro hS
  rcases h with ⟨_, _, C, _, _, h⟩ | ⟨_, _, _, _, _, h, _⟩
  · exact h.elim
      (fun hx => componentVerts_outside C hx.1 (Or.inl (S.carrier.edge_vert hS)))
      (fun hy => componentVerts_outside C hy.1 (Or.inl (S.carrier.edge_vert hS.symm)))
  · exact h hS

def retiredVerts (S S' : LadderSubdivision G) : Set V :=
  S.carrier.verts \ S'.carrier.verts

/-- The support, incidence and boundary facts used in the rigid-edge
potential argument for a change of one segment. -/
structure RigidPotentialStep (S S' : LadderSubdivision G) (Z : Set V) (e : LadderEdge)
    (C : Set V) (x y : V) : Prop where
  old_hubs : Disjoint S.carrier.verts Z
  new_hubs : Disjoint S'.carrier.verts Z
  exterior : C ⊆ (S.carrier.verts ∪ Z)ᶜ
  exterior_closed : ∀ ⦃u v⦄, u ∈ C → v ∉ S.carrier.verts ∪ Z → G.Adj u v → v ∈ C
  proper : componentFeet S C ⊆ segmentVerts S e
  unchanged : ∀ f ≠ e, segmentVerts S' f = segmentVerts S f
  new_support : segmentVerts S' e ⊆ segmentVerts S e ∪ C
  chord_taken : ∀ {u v}, u ∈ S.carrier.verts → v ∈ S.carrier.verts →
    ¬ S.carrier.Adj u v → S'.carrier.Adj u v → u ∈ segmentVerts S e ∧ v ∈ segmentVerts S e
  ends_ne : x ≠ y
  first_mem : x ∈ segmentVerts S' e
  last_mem : y ∈ segmentVerts S' e
  retired_connected : (G.induce (retiredVerts S S')).Connected
  first_touches : ∃ u ∈ retiredVerts S S', S.carrier.Adj x u
  last_touches : ∃ u ∈ retiredVerts S S', G.Adj y u

private theorem subset_component {T D : Set V} (hD : D ⊆ Tᶜ)
    (hc : (G.induce D).Connected) :
    ∃ C : ExteriorComponent G T, D ⊆ componentVerts C := by
  obtain ⟨x⟩ := hc.nonempty
  let f : G.induce D →g delete G T := ⟨fun y => ⟨y.val, hD y.property⟩, fun h => h⟩
  refine ⟨(delete G T).connectedComponentMk (f x), ?_⟩
  intro y hy
  exact ⟨f ⟨y, hy⟩, ConnectedComponent.sound ((hc.preconnected ⟨y, hy⟩ x).map f), rfl⟩

private theorem connected_subset_of_closed {D C : Set V}
    (hc : (G.induce D).Connected) (hmeet : (D ∩ C).Nonempty)
    (hclosed : ∀ ⦃u v⦄, u ∈ C → v ∈ D → G.Adj u v → v ∈ C) :
    D ⊆ C := by
  obtain ⟨u, huD, huC⟩ := hmeet
  intro v hvD
  have keeps {a b : D} (p : (G.induce D).Walk a b) : a.val ∈ C → b.val ∈ C := by
    induction p with
    | nil => exact id
    | @cons a b c hab p ih => exact fun ha => ih (hclosed ha b.property hab)
  obtain ⟨p⟩ := hc.preconnected ⟨u, huD⟩ ⟨v, hvD⟩
  exact keeps p huC

namespace RigidPotentialStep

variable {S S' : LadderSubdivision G} {Z : Set V} {e : LadderEdge} {C : Set V} {x y : V}
variable (R : RigidPotentialStep S S' Z e C x y)
include R

private theorem retained {a : V} (ha : a ∈ S.carrier.verts) (hne : a ∉ segmentVerts S e) :
    a ∈ S'.carrier.verts := by
  obtain ⟨f, hf⟩ := mem_segment_of_carrier ha
  have hfe : f ≠ e := fun he => hne (he ▸ hf)
  exact segment_subset S' f ((Set.ext_iff.mp (R.unchanged f hfe) a).mpr hf)

private theorem not_new_segment {a : V} (ha : a ∈ S.carrier.verts)
    (hne : a ∉ segmentVerts S e) : a ∉ segmentVerts S' e := by
  intro hn
  exact (R.new_support hn).elim hne (fun h => R.exterior h (Or.inl ha))

private theorem retired_outside : retiredVerts S S' ⊆ (S'.carrier.verts ∪ Z)ᶜ := by
  rintro u ⟨hu, hu'⟩ (h | h)
  · exact hu' h
  · exact Set.disjoint_left.mp R.old_hubs hu h

private theorem feet_of_retired {D : Set V} (hD : retiredVerts S S' ⊆ D) :
    x ∈ componentFeet S' D ∧ y ∈ componentFeet S' D := by
  obtain ⟨a, ha, hax⟩ := R.first_touches
  obtain ⟨b, hb, hby⟩ := R.last_touches
  exact ⟨⟨segment_subset S' e R.first_mem, a, hD ha, S.carrier.adj_sub hax⟩,
    ⟨segment_subset S' e R.last_mem, b, hD hb, hby⟩⟩

private theorem rigid_of_retired_and_off_segment {D : Set V} (hD : retiredVerts S S' ⊆ D)
    {a : V} (ha : a ∈ componentFeet S' D) (hne : a ∉ segmentVerts S' e) :
    RigidFeet S' (componentFeet S' D) := by
  intro f
  by_contra! h
  have hxy := R.feet_of_retired hD
  have hef := segment_eq_of_two_common S' R.ends_ne R.first_mem R.last_mem
    (h x hxy.1) (h y hxy.2)
  exact hne (hef.symm ▸ h a ha)

private theorem rigid_component_outside {B : ExteriorComponent G (S.carrier.verts ∪ Z)}
    (hB : RigidFeet S (componentFeet S (componentVerts B))) :
    componentVerts B ⊆ (S'.carrier.verts ∪ Z)ᶜ := by
  have hDisj : Disjoint (componentVerts B) C := by
    by_contra h
    have hBC : componentVerts B ⊆ C := connected_subset_of_closed
      (componentVerts_connected B) (not_disjoint_iff_nonempty_inter.mp h)
      (fun _ _ hu hv huv => R.exterior_closed hu (componentVerts_outside B hv) huv)
    obtain ⟨a, ha, hne⟩ := hB e
    exact hne (R.proper ⟨ha.1, ha.2.imp (fun _ h => ⟨hBC h.1, h.2⟩)⟩)
  rintro u hu (hu' | huZ)
  · obtain ⟨f, hf⟩ := mem_segment_of_carrier hu'
    by_cases he : f = e
    · subst f
      refine (R.new_support hf).elim
        (fun h => componentVerts_outside B hu (Or.inl (segment_subset S e h)))
        (Set.disjoint_left.mp hDisj hu)
    · exact componentVerts_outside B hu
        (Or.inl (segment_subset S f ((Set.ext_iff.mp (R.unchanged f he) u).mp hf)))
  · exact componentVerts_outside B hu (Or.inr huZ)

private theorem rigid_component_after_loss {B : ExteriorComponent G (S.carrier.verts ∪ Z)}
    (hB : RigidFeet S (componentFeet S (componentVerts B)))
    (hlost : (componentFeet S (componentVerts B) ∩ retiredVerts S S').Nonempty) :
    ∃ B' : ExteriorComponent G (S'.carrier.verts ∪ Z),
      componentVerts B ⊆ componentVerts B' ∧ retiredVerts S S' ⊆ componentVerts B' ∧
      RigidFeet S' (componentFeet S' (componentVerts B')) := by
  obtain ⟨a, ⟨_, b, hb, hab⟩, ha⟩ := hlost
  have hc : (G.induce (componentVerts B ∪ retiredVerts S S')).Connected :=
    SimpleGraph.connected_induce_union (componentVerts_connected B).preconnected
      R.retired_connected.preconnected hb ha hab.symm
  obtain ⟨B', hB'⟩ := subset_component
    (union_subset (R.rigid_component_outside hB) R.retired_outside) hc
  have hin : componentVerts B ⊆ componentVerts B' := subset_union_left.trans hB'
  have hR : retiredVerts S S' ⊆ componentVerts B' := subset_union_right.trans hB'
  obtain ⟨z, hz, hz'⟩ := hB e
  exact ⟨B', hin, hR, R.rigid_of_retired_and_off_segment hR
    ⟨R.retained hz.1 hz', hz.2.imp (fun _ h => ⟨hin h.1, h.2⟩)⟩
    (R.not_new_segment hz.1 hz')⟩

private theorem rigid_component_survives {B : ExteriorComponent G (S.carrier.verts ∪ Z)}
    (hB : RigidFeet S (componentFeet S (componentVerts B))) :
    ∃ B' : ExteriorComponent G (S'.carrier.verts ∪ Z),
      componentVerts B ⊆ componentVerts B' ∧
      componentFeet S (componentVerts B) ⊆ componentVerts B' ∪ S'.carrier.verts ∧
      RigidFeet S' (componentFeet S' (componentVerts B')) := by
  classical
  by_cases hlost : (componentFeet S (componentVerts B) ∩ retiredVerts S S').Nonempty
  · obtain ⟨B', hB', hR, hr⟩ := R.rigid_component_after_loss hB hlost
    refine ⟨B', hB', ?_, hr⟩
    intro a ha
    by_cases ha' : a ∈ S'.carrier.verts
    · exact Or.inr ha'
    · exact Or.inl (hR ⟨ha.1, ha'⟩)
  obtain ⟨B', hB'⟩ := subset_component (R.rigid_component_outside hB) (componentVerts_connected B)
  have hRetained : componentFeet S (componentVerts B) ⊆ S'.carrier.verts :=
    fun a ha => by_contra (fun hn => hlost ⟨a, ha, ha.1, hn⟩)
  refine ⟨B', hB', hRetained.trans subset_union_right, fun f => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hB f
  refine ⟨z, ⟨hRetained hz, hz.2.imp (fun _ h => ⟨hB' h.1, h.2⟩)⟩, ?_⟩
  by_cases he : f = e
  · subst f
    exact R.not_new_segment hz.1 hz'
  · rwa [R.unchanged f he]

private theorem chord_after_loss {u v : V} (hE : G.Adj u v)
    (hB : RigidChord S u v) (hu : u ∈ retiredVerts S S') :
    ∃ B' : ExteriorComponent G (S'.carrier.verts ∪ Z),
      retiredVerts S S' ⊆ componentVerts B' ∧
      RigidFeet S' (componentFeet S' (componentVerts B')) ∧ (componentBridge B').Adj u v := by
  have hue : u ∈ segmentVerts S e := by
    obtain ⟨f, hf⟩ := mem_segment_of_carrier hu.1
    by_contra h
    have hef : f ≠ e := fun he => h (he ▸ hf)
    exact hu.2 (segment_subset S' f ((Set.ext_iff.mp (R.unchanged f hef) u).mpr hf))
  have hve : v ∉ segmentVerts S e := by
    obtain ⟨a, ha, hne⟩ := hB.2.2.2 e
    intro hv
    exact hne (ha.elim (fun h => h.symm ▸ hue) (fun h => h.symm ▸ hv))
  obtain ⟨B', hR⟩ := subset_component R.retired_outside R.retired_connected
  have hv := R.retained hB.2.1 hve
  exact ⟨B', hR, R.rigid_of_retired_and_off_segment hR ⟨hv, u, hR hu, hE.symm⟩
    (R.not_new_segment hB.2.1 hve), hE, Or.inl ⟨hR hu, Or.inr (Or.inl hv)⟩⟩

theorem rigidGraph_le_after : rigidGraph S Z ≤ rigidGraph S' Z := by
  rintro u v (⟨hu, hv, B, hB, hE, he⟩ | ⟨hu, hv, hE, hB⟩)
  · obtain ⟨B', hB', hFeet, hr⟩ := R.rigid_component_survives hB
    have stays {a b : V} (ha : a ∈ componentVerts B ∪ (S.carrier.verts ∪ Z))
        (hb : b ∈ componentVerts B) (hab : G.Adj a b) :
        a ∈ componentVerts B' ∪ (S'.carrier.verts ∪ Z) := by
      rcases ha with ha | (ha | ha)
      · exact Or.inl (hB' ha)
      · exact (hFeet ⟨ha, b, hb, hab⟩).imp_right Or.inl
      · exact Or.inr (Or.inr ha)
    exact Or.inl ⟨hu, hv, B', hr, hE, he.imp
      (fun h => ⟨hB' h.1, stays h.2 h.1 hE.symm⟩) (fun h => ⟨hB' h.1, stays h.2 h.1 hE⟩)⟩
  · -- First handle the case where an endpoint joins the retired component.
    by_cases hu' : u ∈ S'.carrier.verts
    · by_cases hv' : v ∈ S'.carrier.verts
      · refine Or.inr ⟨hu, hv, hE, hu', hv', ?_, ?_⟩
        · intro h
          obtain ⟨huE, hvE⟩ := R.chord_taken hB.1 hB.2.1 hB.2.2.1 h
          obtain ⟨a, ha, hne⟩ := hB.2.2.2 e
          exact hne (ha.elim (fun h => h.symm ▸ huE) (fun h => h.symm ▸ hvE))
        · intro f
          obtain ⟨a, ha, hne⟩ := hB.2.2.2 f
          use a, ha
          by_cases h : f = e
          · subst f
            exact R.not_new_segment (ha.elim (fun h => h.symm ▸ hB.1)
              (fun h => h.symm ▸ hB.2.1)) hne
          · rwa [R.unchanged f h]
      · obtain ⟨B', _, hr, he⟩ := R.chord_after_loss hE.symm (rigidChord_symm hB) ⟨hB.2.1, hv'⟩
        exact Or.inl ⟨hu, hv, B', hr, he.symm⟩
    · obtain ⟨B', _, hr, he⟩ := R.chord_after_loss hE hB ⟨hB.1, hu'⟩
      exact Or.inl ⟨hu, hv, B', hr, he⟩

private theorem retired_in_rigid_component {u v : V} (hu : u ∈ retiredVerts S S')
    (h : (rigidGraph S Z).Adj u v) :
    ∃ B' : ExteriorComponent G (S'.carrier.verts ∪ Z),
      retiredVerts S S' ⊆ componentVerts B' ∧
      RigidFeet S' (componentFeet S' (componentVerts B')) := by
  rcases h with ⟨_, _, B, hB, hE, he⟩ | ⟨_, _, hE, hB⟩
  · rcases he with ⟨he, _⟩ | ⟨he, _⟩
    · exact (componentVerts_outside B he (Or.inl hu.1)).elim
    · obtain ⟨B', _, hR, hr⟩ := R.rigid_component_after_loss hB
        ⟨u, ⟨hu.1, v, he, hE⟩, hu⟩
      exact ⟨B', hR, hr⟩
  · obtain ⟨B', hR, hr, _⟩ := R.chord_after_loss hE hB hu
    exact ⟨B', hR, hr⟩

/-- A proper replacement preserves all rigid-bridge edges and strictly
increases their number when it retires a rigid attachment. -/
theorem rigidEdgeCount_lt_after [Finite V] {u v : V}
    (hu : u ∈ retiredVerts S S') (ha : (rigidGraph S Z).Adj u v) :
    (rigidGraph S Z).edgeSet.ncard < (rigidGraph S' Z).edgeSet.ncard := by
  obtain ⟨B', hR, hBr⟩ := R.retired_in_rigid_component hu ha
  obtain ⟨a, ha, hxa⟩ := R.first_touches
  have hx := segment_subset S' e R.first_mem
  have hnew : (rigidGraph S' Z).Adj x a :=
    Or.inl ⟨Set.disjoint_left.mp R.new_hubs hx, Set.disjoint_left.mp R.old_hubs ha.1,
      B', hBr, S.carrier.adj_sub hxa, Or.inr ⟨hR ha, Or.inr (Or.inl hx)⟩⟩
  have hs : (rigidGraph S Z).edgeSet ⊂ (rigidGraph S' Z).edgeSet :=
    ssubset_iff_exists.mpr ⟨SimpleGraph.edgeSet_mono R.rigidGraph_le_after,
      s(x, a), (rigidGraph S' Z).mem_edgeSet.mpr hnew,
      fun h => rigidGraph_avoids_carrier ((rigidGraph S Z).mem_edgeSet.mp h) hxa⟩
  exact Set.ncard_lt_ncard hs

end RigidPotentialStep

private def insideWalk {u v : V} (p : G.Walk u v) : Set V :=
  {a | a ∈ p.support ∧ a ≠ u ∧ a ≠ v}

private theorem path_interior_properties {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hI : (insideWalk p).Nonempty) :
    (G.induce (insideWalk p)).Connected ∧
      (∃ a ∈ insideWalk p, p.toSubgraph.Adj u a) ∧
      (∃ a ∈ insideWalk p, p.toSubgraph.Adj a v) := by
  obtain ⟨x, hx, hxu, hxv⟩ := hI
  obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have h0 : j ≠ 0 := fun h => hxu (hj.symm.trans (h ▸ p.getVert_zero))
  have hL : j ≠ p.length := fun h => hxv (hj.symm.trans (h ▸ p.getVert_length))
  have hlen : 1 < p.length := by omega
  have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hnil' : ¬ p.dropLast.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_dropLast]
    omega
  have hpre (z : V) :
      z ∈ p.dropLast.support ↔ z ∈ p.support ∧ z ≠ v := by
    have he := p.support_dropLast_concat hnil
    have hd := hp.support_nodup
    rw [← he] at hd
    have hv : v ∉ p.dropLast.support := fun hm =>
      List.disjoint_of_nodup_append hd hm (by simp)
    rw [← he, List.mem_append, List.mem_singleton]
    exact ⟨fun hz => ⟨Or.inl hz, fun hh => hv (hh ▸ hz)⟩, fun hz => hz.1.resolve_right hz.2⟩
  have heq : insideWalk p = {z | z ∈ p.dropLast.tail.support} := by
    ext z
    have hs := hpre z
    have ht := p.dropLast.cons_support_tail hnil'
    have hnd := hp.dropLast.support_nodup
    rw [← ht, List.nodup_cons] at hnd
    rw [← ht, List.mem_cons] at hs
    exact ⟨fun ⟨hx, hstart, hfinish⟩ => (hs.mpr ⟨hx, hfinish⟩).resolve_left hstart,
      fun hx => ⟨(hs.mp (Or.inr hx)).1, fun h => hnd.1 (h ▸ hx), (hs.mp (Or.inr hx)).2⟩⟩
  have interior (k : ℕ) (hk : 0 < k) (hk' : k < p.length) :
      p.getVert k ∈ insideWalk p :=
    ⟨p.getVert_mem_support _, fun h => hk.ne' ((hp.getVert_eq_start_iff hk'.le).mp h),
      fun h => hk'.ne ((hp.getVert_eq_end_iff hk'.le).mp h)⟩
  refine ⟨heq.symm ▸ p.dropLast.tail.connected_induce_support,
    ⟨p.snd, interior 1 (by omega) hlen, p.toSubgraph_adj_snd hnil⟩,
    ⟨p.penultimate, interior _ (by omega) (by omega), p.toSubgraph_adj_penultimate hnil⟩⟩

private theorem supports_of_equal_walk_graph {u v a b : V} {p : G.Walk u v} {q : G.Walk a b}
    (h : p.toSubgraph = q.toSubgraph) :
    {x | x ∈ p.support} = {x | x ∈ q.support} := by
  rw [← p.verts_toSubgraph, ← q.verts_toSubgraph, h]

private theorem walkGraph_le_carrier (S : LadderSubdivision G) (i : LadderEdge) :
    (S.path i).toSubgraph ≤ S.carrier :=
  le_iSup (fun i => (S.path i).toSubgraph) i

/-- The actual prefix–bypass–suffix replacement has the support,
boundary and edge incidences required by the potential argument. -/
theorem rigidPotentialStep_of_bypass (S S' : LadderSubdivision G) (Z C : Set V)
    (e : LadderEdge) {x y : V} (hne : x ≠ y)
    (before : G.Walk (S.vertex e.start) x) (middle bypass : G.Walk x y)
    (after : G.Walk y (S.vertex e.finish))
    (hpath : S.path e = (before.append middle).append after)
    (hnew : (S'.path e).toSubgraph = ((before.append bypass).append after).toSubgraph)
    (hother : ∀ f ≠ e, (S'.path f).toSubgraph = (S.path f).toSubgraph)
    (hI : ∃ a ∈ middle.support, a ≠ x ∧ a ≠ y)
    (old_hubs : Disjoint S.carrier.verts Z)
    (hC : C ⊆ (S.carrier.verts ∪ Z)ᶜ)
    (hclosed : ∀ ⦃u v⦄, u ∈ C → v ∉ S.carrier.verts ∪ Z → G.Adj u v → v ∈ C)
    (hproper : componentFeet S C ⊆ segmentVerts S e)
    (hoff : ∀ a ∈ bypass.support, a ≠ x → a ≠ y → a ∈ C) :
    RigidPotentialStep S S' Z e C x y ∧
      retiredVerts S S' = {a | a ∈ middle.support ∧ a ≠ x ∧ a ≠ y} := by
  have ho (f : LadderEdge) (hf : f ≠ e) : segmentVerts S' f = segmentVerts S f :=
    supports_of_equal_walk_graph (hother f hf)
  have hn : segmentVerts S' e = {a | a ∈ ((before.append bypass).append after).support} :=
    supports_of_equal_walk_graph hnew
  have hM : (G.induce (insideWalk middle)).Connected ∧
      (∃ a ∈ insideWalk middle, middle.toSubgraph.Adj x a) ∧
      (∃ a ∈ insideWalk middle, middle.toSubgraph.Adj a y) :=
    path_interior_properties (Walk.IsPath.of_append_right ((hpath ▸ S.isPath e).of_append_left)) hI
  have hB (a : V) (ha : a ∈ before.support) : a ∈ segmentVerts S e := by
    change a ∈ (S.path e).support
    rw [hpath, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
    exact Or.inl (Or.inl ha)
  have hA (a : V) (ha : a ∈ after.support) : a ∈ segmentVerts S e := by
    change a ∈ (S.path e).support
    rw [hpath, Walk.mem_support_append_iff]
    exact Or.inr ha
  have hsub : segmentVerts S' e ⊆ segmentVerts S e ∪ C := by
    rw [hn]
    intro a ha
    change a ∈ ((before.append bypass).append after).support at ha
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at ha
    rcases ha with (ha | ha) | ha
    · exact Or.inl (hB a ha)
    · by_cases hax : a = x
      · exact Or.inl (hB a (hax ▸ before.end_mem_support))
      · by_cases hay : a = y
        · exact Or.inl (hA a (hay ▸ after.start_mem_support))
        · exact Or.inr (hoff a ha hax hay)
    · exact Or.inl (hA a ha)
  have hRetired : retiredVerts S S' = insideWalk middle := by
    ext a
    constructor
    · rintro ⟨ha, ha'⟩
      obtain ⟨f, hf⟩ := mem_segment_of_carrier ha
      have hne' : f = e := by
        by_contra h
        exact ha' (segment_subset S' f ((Set.ext_iff.mp (ho f h) a).mpr hf))
      subst f
      change a ∈ (S.path e).support at hf
      rw [hpath, Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hf
      have noEarly (h : a ∈ before.support) : False := by
        apply ha' (segment_subset S' e ((Set.ext_iff.mp hn a).mpr ?_))
        exact (Walk.mem_support_append_iff _ _).mpr
          (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inl h)))
      have noLate (h : a ∈ after.support) : False := by
        apply ha' (segment_subset S' e ((Set.ext_iff.mp hn a).mpr ?_))
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr h)
      exact ⟨(hf.resolve_right noLate).resolve_left noEarly,
        fun h => noEarly (h ▸ before.end_mem_support),
        fun h => noLate (h ▸ after.start_mem_support)⟩
    · rintro ⟨hm, hmx, hmy⟩
      have hmid : a ∈ (before.append middle).support :=
        (Walk.mem_support_append_iff _ _).mpr (Or.inr hm)
      have hOld : a ∈ segmentVerts S e := by
        change a ∈ (S.path e).support
        rw [hpath]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inl hmid)
      have hp := hpath ▸ S.isPath e
      have hBefore : a ∉ before.support := fun h =>
        (hp.of_append_left.ne_of_mem_support_of_append hmx h hm) rfl
      have hAfter : a ∉ after.support := fun h =>
        (hp.ne_of_mem_support_of_append hmy hmid h) rfl
      have hOutside : a ∉ range S.vertex :=
        S.avoidsBranches e _ hOld (fun h => hBefore (h ▸ before.start_mem_support))
          (fun h => hAfter (h ▸ after.end_mem_support))
      refine ⟨segment_subset S e hOld, fun ha' => ?_⟩
      obtain ⟨f, hf⟩ := mem_segment_of_carrier ha'
      by_cases he : f = e
      · subst f
        rw [hn] at hf
        change a ∈ ((before.append bypass).append after).support at hf
        rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hf
        have haB := (hf.resolve_right hAfter).resolve_left hBefore
        exact hC (hoff a haB hmx hmy) (Or.inl (segment_subset S e hOld))
      · exact S.privateInteriors (fun h => he h.symm) a hOld
          (fun h => hOutside ⟨e.start, h.symm⟩) (fun h => hOutside ⟨e.finish, h.symm⟩)
          ((Set.ext_iff.mp (ho f he) a).mp hf) (fun h => hOutside ⟨f.start, h.symm⟩)
          (fun h => hOutside ⟨f.finish, h.symm⟩)
  have hmiddle : middle.toSubgraph ≤ S.carrier := by
    apply le_trans _ (walkGraph_le_carrier S e)
    rw [hpath, Walk.toSubgraph_append, Walk.toSubgraph_append]
    exact le_sup_right.trans le_sup_left
  refine ⟨⟨old_hubs, ?_, hC, hclosed, hproper, ho, hsub, ?_, hne, ?_, ?_,
    hRetired.symm ▸ hM.1, ?_, ?_⟩, hRetired⟩
  · refine Set.disjoint_left.mpr (fun a ha haZ => ?_)
    obtain ⟨f, hf⟩ := mem_segment_of_carrier ha
    by_cases he : f = e
    · subst f
      exact (hsub hf).elim (fun hs => Set.disjoint_left.mp old_hubs (segment_subset S e hs) haZ)
        (fun hs => hC hs (Or.inr haZ))
    · exact Set.disjoint_left.mp old_hubs
        (segment_subset S f ((Set.ext_iff.mp (ho f he) a).mp hf)) haZ
  · intro a b ha hb hab hab'
    rw [LadderSubdivision.carrier, Subgraph.iSup_adj] at hab'
    obtain ⟨f, hf⟩ := hab'
    by_cases he : f = e
    · subst f
      rw [hnew, Walk.toSubgraph_append, Walk.toSubgraph_append, Subgraph.sup_adj, Subgraph.sup_adj] at hf
      rw [LadderSubdivision.carrier, Subgraph.iSup_adj] at hab
      have staying_old :
          ((before.toSubgraph ⊔ middle.toSubgraph) ⊔ after.toSubgraph).Adj a b → False := by
        intro h
        apply hab ⟨e, ?_⟩
        simpa only [hpath, Walk.toSubgraph_append] using h
      rcases hf with (hf | hf) | hf
      · exact (staying_old (Or.inl (Or.inl hf))).elim
      · have on (z : V) (hz : z ∈ S.carrier.verts) (hzb : z ∈ bypass.support) :
            z ∈ segmentVerts S e := by
          by_cases hzx : z = x
          · exact hB z (hzx ▸ before.end_mem_support)
          · by_cases hzy : z = y
            · exact hA z (hzy ▸ after.start_mem_support)
            · exact (hC (hoff z hzb hzx hzy) (Or.inl hz)).elim
        exact ⟨on a ha (Walk.mem_support_of_adj_toSubgraph hf),
          on b hb (Walk.mem_support_of_adj_toSubgraph hf.symm)⟩
      · exact (staying_old (Or.inr hf)).elim
    · rw [hother f he] at hf
      exact (hab ((walkGraph_le_carrier S f).2 hf)).elim
  · rw [hn]
    exact (Walk.mem_support_append_iff _ _).mpr
      (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inl before.end_mem_support)))
  · rw [hn]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr after.start_mem_support)
  · obtain ⟨a, ha, h⟩ := hM.2.1
    exact ⟨a, hRetired.symm ▸ ha, hmiddle.2 h⟩
  · obtain ⟨a, ha, h⟩ := hM.2.2
    exact ⟨a, hRetired.symm ▸ ha, G.adj_symm ((middle.toSubgraph).adj_sub h)⟩

/-- A feasible subdivision can be chosen to maximise the number of
rigid-bridge edges with its branch embedding fixed. -/
theorem exists_maximal_rigid_edge_count [Finite V] {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs) :
    ∃ S₀ : LadderSubdivision G, S₀.vertex = S.vertex ∧ Nonempty (FeasibleMould S₀ hubs) ∧
      ∀ S₁ : LadderSubdivision G, S₁.vertex = S.vertex → Nonempty (FeasibleMould S₁ hubs) →
        (rigidGraph S₁ (range hubs)).edgeSet.ncard ≤ (rigidGraph S₀ (range hubs)).edgeSet.ncard := by
  classical
  let count (S₁ : LadderSubdivision G) := (rigidGraph S₁ (range hubs)).edgeSet.ncard
  let P (n : ℕ) := ∃ S₁ : LadderSubdivision G,
    S₁.vertex = S.vertex ∧ Nonempty (FeasibleMould S₁ hubs) ∧ count S₁ = n
  have bound (S₁ : LadderSubdivision G) : count S₁ ≤ G.edgeSet.ncard :=
    ncard_le_ncard (SimpleGraph.edgeSet_mono (rigidGraph_le S₁ (range hubs)))
  have hInit : P (count S) := ⟨S, rfl, ⟨M⟩, rfl⟩
  obtain ⟨S₀, hv, hm, hs⟩ := Nat.findGreatest_spec (P := P) (bound S) hInit
  refine ⟨S₀, hv, hm, fun S₁ hv₁ hm₁ => ?_⟩
  change count S₁ ≤ count S₀
  rw [hs]
  exact Nat.le_findGreatest (P := P) (bound S₁) ⟨S₁, hv₁, hm₁, rfl⟩

/-- At a maximal feasible subdivision, a proper bypass between two
vertices of a segment cannot span an attachment of a rigid bridge. -/
theorem no_spanned_rigid_attachment [Finite V] {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs)
    (maximal : ∀ S' : LadderSubdivision G, S'.vertex = S.vertex →
      Nonempty (FeasibleMould S' hubs) →
      (rigidGraph S' (range hubs)).edgeSet.ncard ≤ (rigidGraph S (range hubs)).edgeSet.ncard)
    (e : LadderEdge) {l k r : ℕ} (hl : l < k) (hr : k < r) (hR : r ≤ (S.path e).length)
    (Q : G.Walk ((S.path e).getVert l) ((S.path e).getVert r)) (hQ : Q.IsPath)
    {C : Set V} (hC : C ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hoff : ∀ z ∈ Q.support, z ≠ (S.path e).getVert l → z ≠ (S.path e).getVert r → z ∈ C)
    (hclosed : ∀ ⦃x y⦄, x ∈ C → y ∉ S.carrier.verts ∪ range hubs → G.Adj x y → y ∈ C)
    (hproper : componentFeet S C ⊆ segmentVerts S e) {v : V} :
    ¬ (rigidGraph S (range hubs)).Adj ((S.path e).getVert k) v := by
  intro hv
  let p := S.path e
  let q := p.take r
  let before := q.take l
  let middle := q.drop l
  let after := p.drop r
  have hx : q.getVert l = p.getVert l := by
    change (p.take r).getVert l = p.getVert l
    rw [Walk.take_getVert, min_eq_right (hl.trans hr).le]
  let bypass := Q.copy hx.symm rfl
  have hB : bypass.IsPath := by
    simpa only [bypass, Walk.isPath_def, Walk.support_copy] using hQ
  have hOff (z : V) (hz : z ∈ bypass.support) (hzl : z ≠ q.getVert l)
      (hzr : z ≠ p.getVert r) : z ∈ C := by
    apply hoff z _ _ hzr
    · simpa only [bypass, Walk.support_copy] using hz
    · rwa [hx] at hzl
  have hne : q.getVert l ≠ p.getVert r := by
    rw [hx]
    exact fun h => (hl.trans hr).ne ((S.isPath e).getVert_injOn
      (show l ≤ p.length from (hl.trans hr).le.trans hR) hR h)
  have hpath : S.path e = (before.append middle).append after := by
    change p = (((p.take r).take l).append ((p.take r).drop l)).append (p.drop r)
    rw [Walk.append_take_drop_eq, Walk.append_take_drop_eq]
  have hproper' (x : V) (hx : x ∈ S.carrier.verts) (h : ∃ y ∈ C, G.Adj x y) :
      x ∈ (S.path e).support := hproper ⟨hx, h⟩
  obtain ⟨S', hv', hother, hnew, hM⟩ := exists_feasible_proper_reroute M e hne
    before middle bypass after hpath hB hC hOff hclosed hproper'
  have hmid : p.getVert k ∈ insideWalk middle := by
    refine ⟨?_, ?_, ?_⟩
    · change p.getVert k ∈ ((p.take r).drop l).support
      simpa only [Walk.drop_getVert, Nat.add_sub_of_le hl.le, Walk.take_getVert,
        min_eq_right hr.le] using ((p.take r).drop l).getVert_mem_support (k - l)
    · rw [hx]
      exact fun h => hl.ne (((S.isPath e).getVert_injOn
        (show k ≤ p.length from hr.le.trans hR)
        (show l ≤ p.length from (hl.trans hr).le.trans hR) h).symm)
    · exact fun h => hr.ne ((S.isPath e).getVert_injOn
        (show k ≤ p.length from hr.le.trans hR) hR h)
  obtain ⟨hstep, hRetired⟩ := rigidPotentialStep_of_bypass S S' (range hubs) C e hne
    before middle bypass after hpath hnew hother ⟨p.getVert k, hmid⟩
    M.outside.symm hC hclosed hproper hOff
  have hret : p.getVert k ∈ retiredVerts S S' := (Set.ext_iff.mp hRetired _).mpr hmid
  exact (hstep.rigidEdgeCount_lt_after hret hv).not_ge (maximal S' hv' hM)

end Paper2.ExtNT2016
