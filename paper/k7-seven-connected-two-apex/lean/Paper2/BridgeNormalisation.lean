module

public import Paper2.Returns
public import Paper2.HandoffStationary

/-! Proper rerouting of a linkage and the two-vertex pockets of Lemma 5.4. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V ι : Type} {G : SimpleGraph V} {left right : ι → V}

/-- A family of disjoint nontrivial paths with fixed indexed ends. -/
@[ext]
structure RailLinkage (G : SimpleGraph V) (left right : ι → V) where
  path : ∀ i, G.Walk (left i) (right i)
  isPath : ∀ i, (path i).IsPath
  advances : ∀ i, left i ≠ right i
  disjoint : Pairwise fun i j => Disjoint (walkVertices (path i)) (walkVertices (path j))

def RailLinkage.rail (L : RailLinkage G left right) (i : ι) : Set V :=
  walkVertices (L.path i)

def RailLinkage.vertices (L : RailLinkage G left right) : Set V :=
  ⋃ i, L.rail i

theorem RailLinkage.rail_subset (L : RailLinkage G left right) (i : ι) :
    L.rail i ⊆ L.vertices :=
  subset_iUnion L.rail i

theorem RailLinkage.left_mem (L : RailLinkage G left right) (i : ι) :
    left i ∈ L.rail i :=
  (L.path i).start_mem_support

theorem RailLinkage.right_mem (L : RailLinkage G left right) (i : ι) :
    right i ∈ L.rail i :=
  (L.path i).end_mem_support

/-- A component of the graph induced by an allowed set, represented in
the ambient vertex type. -/
structure ComponentOn (G : SimpleGraph V) (allowed C : Set V) : Prop where
  subset : C ⊆ allowed
  connected : (G.induce C).Connected
  closed : ∀ ⦃u v⦄, u ∈ C → v ∈ allowed → G.Adj u v → v ∈ C

def railNeighbours (G : SimpleGraph V) (C : Set V) : Set V :=
  {v | ∃ u ∈ C, G.Adj u v}

namespace RailLinkage

variable (L : RailLinkage G left right)

/-- Bridges of the union of the rails. An edge of a rail is excluded from the
single-edge case, even when its endpoints are both on the rail. -/
inductive Bridge where
  | edge (u v : V) (adj : G.Adj u v) (hu : u ∈ L.vertices) (hv : v ∈ L.vertices)
      (unused : ∀ i, s(u, v) ∉ (L.path i).edgeSet)
  | component (C : Set V) (hc : ComponentOn G L.verticesᶜ C)

def Bridge.attachments : L.Bridge → Set V
  | .edge u v .. => {u, v}
  | .component C _ => railNeighbours G C ∩ L.vertices

def Bridge.vertices : L.Bridge → Set V
  | .edge u v .. => {u, v}
  | .component C _ => C ∪ (railNeighbours G C ∩ L.vertices)

def Bridge.edges : L.Bridge → Set (Sym2 V)
  | .edge u v .. => {s(u, v)}
  | .component C _ => G.edgeSet ∩ {e | ∃ u ∈ C, u ∈ e}

theorem Bridge.attachments_subset {L : RailLinkage G left right} (B : L.Bridge) :
    B.attachments ⊆ L.vertices := by
  cases B with
  | edge u v adj hu hv unused =>
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hu
      · rwa [Set.mem_singleton_iff.mp hx]
  | component C hc =>
      exact inter_subset_right

/-- One proper rerouting as in KNTW Lemma 2.1. The bypass runs through a
single bridge all of whose attachments lie on the replaced rail. -/
structure ProperReroute (M : RailLinkage G left right) : Prop where
  move : ∃ (i : ι) (x y : V)
    (before : G.Walk (left i) x) (middle bypass : G.Walk x y)
    (after : G.Walk y (right i)) (B : L.Bridge),
    2 ≤ (L.path i).length ∧ x ≠ y ∧
    B.attachments ⊆ L.rail i ∧ bypass.edgeSet ⊆ B.edges ∧
    walkVertices bypass ⊆ B.vertices ∧
    (∀ v ∈ walkVertices bypass, v ≠ x → v ≠ y → v ∉ L.vertices) ∧
    L.path i = (before.append middle).append after ∧
    M.path i = (before.append bypass).append after ∧
    ∀ j, j ≠ i → M.path j = L.path j

/-- KNTW Lemma 2.1 for a disjoint union of nontrivial paths. Its segments
are exactly the paths of the linkage. -/
def _root_.Paper2.KNTWbdtw_2_1 : Prop :=
  ∀ {V ι : Type} [Finite V] {G : SimpleGraph V} {left right : ι → V}
    (L : RailLinkage G left right),
    ∃ M : RailLinkage G left right, Relation.ReflTransGen ProperReroute L M ∧
      ∀ (i : ι) (B : M.Bridge), B.attachments ⊆ M.rail i →
        ∃ (x y : V) (C : Set V), x ∈ M.rail i ∧ y ∈ M.rail i ∧
          ComponentOn G ({x, y} : Set V)ᶜ C ∧ (C ∩ B.vertices).Nonempty ∧
          Disjoint C (M.vertices \ M.rail i)

/-- The vertices used by each rail over a sequence of proper reroutings
occupy disjoint connected sets. -/
structure Footprints (M : RailLinkage G left right) where
  used : ι → Set V
  connected : ∀ i, (G.induce (used i)).Connected
  disjoint : Pairwise fun i j => Disjoint (used i) (used j)
  initial : ∀ i, L.rail i ⊆ used i
  final : ∀ i, M.rail i ⊆ used i

private theorem connected_subset_of_closed {A C : Set V} (hA : (G.induce A).Connected)
    (hmeet : (A ∩ C).Nonempty)
    (hclosed : ∀ ⦃u v⦄, u ∈ C → v ∈ A → G.Adj u v → v ∈ C) :
    A ⊆ C := by
  obtain ⟨a, ha, hc⟩ := hmeet
  intro b hb
  obtain ⟨p⟩ := hA.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have closedWalk {x y : A} (q : (G.induce A).Walk x y) : x.val ∈ C → y.val ∈ C := by
    induction q with
    | nil => exact id
    | @cons x y z h q ih =>
        intro hx
        exact ih (hclosed hx y.property h)
  exact closedWalk p hc

private theorem bridge_meets_other_of_meets_footprint {M N : RailLinkage G left right}
    (F : M.Footprints N) {C : Set V} (hC : ComponentOn G N.verticesᶜ C)
    (j : ι) (hmeets : (F.used j ∩ C).Nonempty) :
    (railNeighbours G C ∩ N.rail j).Nonempty := by
  by_contra h
  have hex : F.used j ⊆ C := connected_subset_of_closed (F.connected j) hmeets (by
    intro u v hu hv huv
    by_cases hvN : v ∈ N.vertices
    · obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp hvN
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (F.disjoint hne) (F.final k hvk) hv
      subst k
      exact (h ⟨v, ⟨u, hu, huv⟩, hvk⟩).elim
    · exact hC.closed hu hvN huv)
  exact hC.subset (hex (F.final j (N.left_mem j))) (N.rail_subset j (N.left_mem j))

private theorem rail_support_connected (i : ι) : (G.induce (L.rail i)).Connected :=
  (L.path i).connected_induce_support

private theorem Footprints.advance {M N P : RailLinkage G left right}
    (F : M.Footprints N) (h : N.ProperReroute P) : Nonempty (M.Footprints P) := by
  classical
  obtain ⟨i, x, y, before, middle, bypass, after, B, _, hxy, htargets, _, hwalk, hoff,
    hN, hP, hstill⟩ := h.move
  have hxN : x ∈ N.rail i := by
    change x ∈ (N.path i).support
    rw [hN]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl before.end_mem_support)))
  have hyN : y ∈ N.rail i := by
    change y ∈ (N.path i).support
    rw [hN]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr after.start_mem_support)
  have hnew : P.rail i ⊆ F.used i ∪ walkVertices bypass := by
    intro z hz
    change z ∈ (P.path i).support at hz
    rw [hP] at hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
      · left
        apply F.final i
        change z ∈ (N.path i).support
        rw [hN]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inl
          ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz)))
      · exact Or.inr hz
    · left
      apply F.final i
      change z ∈ (N.path i).support
      rw [hN]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hav (j : ι) (hne : i ≠ j) : Disjoint (walkVertices bypass) (F.used j) := by
    refine Set.disjoint_left.mpr (fun z hz hzj => ?_)
    by_cases hzx : z = x
    · subst z
      exact Set.disjoint_left.mp (F.disjoint hne) (F.final i hxN) hzj
    by_cases hzy : z = y
    · subst z
      exact Set.disjoint_left.mp (F.disjoint hne) (F.final i hyN) hzj
    have hzOff := hoff z hz hzx hzy
    have hzB := hwalk hz
    cases B with
    | edge u v adj hu hv unused =>
        change z ∈ ({u, v} : Set V) at hzB
        rcases Set.mem_insert_iff.mp hzB with rfl | he
        · exact hzOff hu
        · exact hzOff ((Set.mem_singleton_iff.mp he).symm ▸ hv)
    | component C hc =>
        have hzC : z ∈ C := hzB.elim id (fun h => (hzOff h.2).elim)
        obtain ⟨a, haC, haN⟩ :=
          bridge_meets_other_of_meets_footprint F hc j ⟨z, hzj, hzC⟩
        exact Set.disjoint_left.mp (N.disjoint hne)
          (htargets ⟨haC, N.rail_subset j haN⟩) haN
  let used (j : ι) := if j = i then F.used j ∪ walkVertices bypass else F.used j
  have used_i : used i = F.used i ∪ walkVertices bypass := ite_eq_left rfl
  have other (j : ι) (hj : j ≠ i) : used j = F.used j := ite_eq_right hj
  refine ⟨⟨used, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [used_i]
      exact SimpleGraph.induce_union_connected (F.connected _).preconnected
        bypass.connected_induce_support.preconnected
        ⟨x, F.final i hxN, bypass.start_mem_support⟩
    · rw [other j hj]
      exact F.connected j
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      rw [used_i, other k hjk.symm, Set.disjoint_union_left]
      exact ⟨F.disjoint hjk, hav k hjk⟩
    by_cases hk : k = i
    · subst k
      rw [used_i, other j hj, Set.disjoint_union_right]
      exact ⟨F.disjoint hjk, (hav j hjk.symm).symm⟩
    rw [other j hj, other k hk]
    exact F.disjoint hjk
  · intro j
    by_cases hj : j = i
    · subst j
      rw [used_i]
      exact (F.initial _).trans subset_union_left
    · rw [other j hj]
      exact F.initial j
  · intro j
    by_cases hj : j = i
    · subst j
      rwa [used_i]
    · rw [other j hj, RailLinkage.rail, hstill j hj]
      exact F.final j

theorem footprints_of_proper_reroutes {M : RailLinkage G left right}
    (h : Relation.ReflTransGen ProperReroute L M) : Nonempty (L.Footprints M) := by
  induction h with
  | refl =>
      exact ⟨⟨L.rail, rail_support_connected L, L.disjoint, fun _ => Subset.rfl,
        fun _ => Subset.rfl⟩⟩
  | tail _ hstep ih =>
      obtain ⟨F⟩ := ih
      exact F.advance hstep

end RailLinkage


/-- The graph of a section on the ambient vertex type. Vertices outside its
allowed set have no incident edges. -/
def railSection (G : SimpleGraph V) (allowed : Set V) : SimpleGraph V where
  Adj u v := u ∈ allowed ∧ v ∈ allowed ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2⟩

theorem railSection_le (G : SimpleGraph V) (allowed : Set V) : railSection G allowed ≤ G :=
  fun _ _ h => h.2.2

def railEnds (left right : ι → V) (i : ι) : Set V := {left i, right i}

def railPortals (left right : ι → V) : Set V := ⋃ i, railEnds left right i

theorem RailLinkage.railEnds_subset (L : RailLinkage G left right) (i : ι) :
    railEnds left right i ⊆ L.rail i := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact L.left_mem i
  · exact (Set.mem_singleton_iff.mp hx).symm ▸ L.right_mem i

/-- Portal edges joining endpoints of different rails. They are available for
the normalisation argument and will be removed from the resulting linkage. -/
def crossPortalEdges (left right : ι → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i j, i ≠ j ∧ u ∈ railEnds left right i ∧ v ∈ railEnds left right j
  symm := ⟨by
    rintro u v ⟨hne, i, j, hij, hi, hj⟩
    exact ⟨hne.symm, j, i, hij.symm, hj, hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walk_in_section {allowed : Set V} {A : SimpleGraph V}
    (hAdj : ∀ ⦃x y⦄, A.Adj x y → x ∈ allowed ∧ y ∈ allowed)
    {u v : V} (hne : u ≠ v) (p : A.Walk u v) : walkVertices p ⊆ allowed := by
  have hstart : u ∈ allowed := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons h p => exact (hAdj h).1
  suffices aux : ∀ {a b : V} (q : A.Walk a b), a ∈ allowed → walkVertices q ⊆ allowed from
    aux p hstart
  intro a b q
  induction q with
  | nil => simp [walkVertices]
  | @cons a b c h q ih =>
      intro ha x hx
      change x ∈ a :: q.support at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih (hAdj h).2 hx

theorem RailLinkage.rail_in_section {allowed : Set V}
    (L : RailLinkage (railSection G allowed) left right) (i : ι) : L.rail i ⊆ allowed :=
  by
    have h : ∀ ⦃x y : V⦄, (railSection G allowed).Adj x y → x ∈ allowed ∧ y ∈ allowed :=
      fun {_ _} e => ⟨e.1, e.2.1⟩
    exact walk_in_section h (L.advances i) (L.path i)

private theorem component_stays_inside {allowed C area : Set V} {A : SimpleGraph V}
    (hC : ComponentOn A allowed C)
    (hAdj : ∀ ⦃x y⦄, A.Adj x y → y ∈ area)
    (hMeet : (C ∩ area).Nonempty) : C ⊆ area :=
  RailLinkage.connected_subset_of_closed hC.connected hMeet (by intro _ _ _ _ h; exact hAdj h)

namespace RailLinkage

def mapLe {H : SimpleGraph V} (L : RailLinkage G left right) (h : G ≤ H) :
    RailLinkage H left right where
  path i := (L.path i).mapLe h
  isPath i := (L.isPath i).mapLe h
  advances := L.advances
  disjoint := by simpa [walkVertices, Walk.support_mapLe_eq_support] using L.disjoint

@[simp] theorem rail_mapLe {H : SimpleGraph V} (L : RailLinkage G left right) (h : G ≤ H) (i : ι) :
    (L.mapLe h).rail i = L.rail i := by
  simp [mapLe, rail, walkVertices]

@[simp] theorem vertices_mapLe {H : SimpleGraph V} (L : RailLinkage G left right) (h : G ≤ H) :
    (L.mapLe h).vertices = L.vertices := by
  simp [vertices]

private theorem portal_edge_avoids_rail {A : SimpleGraph V}
    (L : RailLinkage A left right) {i : ι} {u v : V} (hu : u ∈ L.rail i) (hv : v ∈ L.rail i) :
    ¬ (crossPortalEdges left right).Adj u v := by
  rintro ⟨_, j, k, hjk, hj, hk⟩
  by_cases hji : j = i
  · subst j
    exact Set.disjoint_left.mp (L.disjoint hjk) hv (L.railEnds_subset k hk)
  · exact Set.disjoint_left.mp (L.disjoint hji) (L.railEnds_subset j hj) hu

theorem edge_in_original_rail {A : SimpleGraph V}
    (L : RailLinkage (A ⊔ crossPortalEdges left right) left right)
    (i : ι) (e : Sym2 V) (he : e ∈ (L.path i).edges) : e ∈ A.edgeSet := by
  induction e using Sym2.ind with
  | h u v =>
      have h := (L.path i).edges_subset_edgeSet he
      change A.Adj u v ∨ (crossPortalEdges left right).Adj u v at h
      exact h.resolve_right (L.portal_edge_avoids_rail
        ((L.path i).fst_mem_support_of_mem_edges he)
        ((L.path i).snd_mem_support_of_mem_edges he))

/-- No path of the linkage can use a cross-rail portal edge, because both
endpoints of every such edge belong to their own fixed rails. -/
def removePortalEdges {A : SimpleGraph V}
    (L : RailLinkage (A ⊔ crossPortalEdges left right) left right) :
    RailLinkage A left right where
  path i := (L.path i).transfer A (edge_in_original_rail L i)
  isPath i := (L.isPath i).transfer _
  advances := L.advances
  disjoint := by simpa [walkVertices] using L.disjoint

@[simp] theorem rail_removePortalEdges {A : SimpleGraph V}
    (L : RailLinkage (A ⊔ crossPortalEdges left right) left right) (i : ι) :
    L.removePortalEdges.rail i = L.rail i := by
  simp [removePortalEdges, rail, walkVertices]

@[simp] theorem vertices_removePortalEdges {A : SimpleGraph V}
    (L : RailLinkage (A ⊔ crossPortalEdges left right) left right) :
    L.removePortalEdges.vertices = L.vertices := by
  simp [vertices]

private def addBridge {A : SimpleGraph V}
    (L : RailLinkage (A ⊔ crossPortalEdges left right) left right)
    (B : L.removePortalEdges.Bridge) : L.Bridge :=
  match B with
  | .edge u v h hu hv hunused => .edge u v (Or.inl h)
      (L.vertices_removePortalEdges ▸ hu) (L.vertices_removePortalEdges ▸ hv)
      (by simpa [removePortalEdges] using hunused)
  | .component C hC => .component C
      ⟨by simpa using hC.subset,
       hC.connected.mono (fun _ _ h => Or.inl h), by
         intro x y hx hy hadj
         apply hC.closed hx (by simpa using hy)
         rcases hadj with h | ⟨_, i, _, _, hxi, _⟩
         · exact h
         · exact (hC.subset hx (L.vertices_removePortalEdges.symm ▸
             L.rail_subset i (L.railEnds_subset i hxi))).elim⟩

private theorem addedBridge_contacts {A : SimpleGraph V}
    (L : RailLinkage (A ⊔ crossPortalEdges left right) left right)
    (B : L.removePortalEdges.Bridge) :
    (L.addBridge B).attachments = B.attachments := by
  cases B with
  | edge => rfl
  | component C hC =>
      ext x
      change (∃ y ∈ C, (A ⊔ crossPortalEdges left right).Adj y x) ∧ x ∈ L.vertices ↔
        (∃ y ∈ C, A.Adj y x) ∧ x ∈ L.removePortalEdges.vertices
      rw [L.vertices_removePortalEdges]
      constructor
      · rintro ⟨⟨y, hy, h | ⟨_, i, _, _, hyi, _⟩⟩, hx⟩
        · exact ⟨⟨y, hy, h⟩, hx⟩
        · exact (hC.subset hy (L.vertices_removePortalEdges.symm ▸
            L.rail_subset i (L.railEnds_subset i hyi))).elim
      · rintro ⟨⟨y, hy, h⟩, hx⟩
        exact ⟨⟨y, hy, Or.inl h⟩, hx⟩

end RailLinkage


/-- The original stationary neighbours of a moving rail, using its bridge
paths inside this section. -/
def RailLinkage.stationaryNeighbours {H : SimpleGraph V}
    (L : RailLinkage H left right) (G : SimpleGraph V) (area stationary : Set V)
    (i : ι) : Set V :=
  {s | s ∈ stationary ∧ ∃ t ∈ L.rail i, ∃ p : G.Walk s t,
    p.IsPath ∧ walkVertices p ⊆ area ∧
      ∀ z ∈ walkVertices p, z ≠ s → z ≠ t → z ∉ stationary ∪ L.vertices}

namespace RailLinkage

variable {A : SimpleGraph V} {L M : RailLinkage A left right}
  {x y : V} {C : Set V} {i : ι}

private theorem bridge_inside {area : Set V}
    (hAdj : ∀ ⦃u v⦄, A.Adj u v → u ∈ area ∧ v ∈ area)
    (B : M.Bridge) (hB : B.attachments.Nonempty) : B.vertices ⊆ area := by
  cases B with
  | edge u v h hu hv he =>
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hv
      · exact (hAdj h).1
      · exact (Set.mem_singleton_iff.mp hv).symm ▸ (hAdj h).2
  | component D hD =>
      obtain ⟨a, ⟨b, hb, hba⟩, ha⟩ := hB
      have hsub : D ⊆ area :=
        component_stays_inside hD (by intro _ _ h; exact (hAdj h).2) ⟨b, hb, (hAdj hba).1⟩
      rintro z (hz | ⟨⟨u, hu, huz⟩, hz⟩)
      · exact hsub hz
      · exact (hAdj huz).2

private theorem footprints_disjoint_pocket (F : L.Footprints M)
    (hx : x ∈ M.rail i) (hy : y ∈ M.rail i)
    (hC : ComponentOn A ({x, y} : Set V)ᶜ C)
    (hCaway : Disjoint C (M.vertices \ M.rail i))
    (j : ι) (hji : j ≠ i) : Disjoint C (F.used j) := by
  refine Set.disjoint_left.mpr (fun z hzC hzF => ?_)
  have hother : Disjoint (F.used j) ({x, y} : Set V) := by
    apply (F.disjoint hji).mono Subset.rfl
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact F.final i hx
    · exact (Set.mem_singleton_iff.mp hv).symm ▸ F.final i hy
  have hF : F.used j ⊆ C := connected_subset_of_closed (F.connected j) ⟨z, hzF, hzC⟩
    (by intro u v hu hv hadj; exact hC.closed hu (Set.disjoint_left.mp hother hv) hadj)
  have hleft := M.left_mem j
  exact Set.disjoint_left.mp hCaway (hF (F.final j hleft))
    ⟨M.rail_subset j hleft, Set.disjoint_left.mp (M.disjoint hji) hleft⟩

private theorem pocket_connected_to_rail (F : L.Footprints M)
    (hx : x ∈ M.rail i) (hy : y ∈ M.rail i)
    (hC : ComponentOn A ({x, y} : Set V)ᶜ C) (B : M.Bridge)
    (hMeet : (C ∩ B.vertices).Nonempty) (hB : B.attachments.Nonempty)
    (hBi : B.attachments ⊆ M.rail i) : (A.induce (C ∪ F.used i)).Connected := by
  have hball : B.attachments ⊆ F.used i := hBi.trans (F.final i)
  by_cases hJoin : (C ∩ F.used i).Nonempty
  · exact SimpleGraph.induce_union_connected hC.connected.preconnected (F.connected i).preconnected hJoin
  obtain ⟨a, haC, haB⟩ := hMeet
  have ha : a ∉ B.attachments := fun h => hJoin ⟨a, haC, hball h⟩
  cases B with
  | edge u v h hu hv he =>
      exact (ha haB).elim
  | component D hD =>
      have haD : a ∈ D := haB.resolve_right ha
      have hDC : D ⊆ C := connected_subset_of_closed hD.connected ⟨a, haD, haC⟩
        (by
          intro u v hu hv hvAdj
          apply hC.closed hu _ hvAdj
          intro he
          apply hD.subset hv
          rcases Set.mem_insert_iff.mp he with rfl | he
          · exact M.rail_subset i hx
          · exact (Set.mem_singleton_iff.mp he).symm ▸ M.rail_subset i hy)
      obtain ⟨b, ⟨z, hz, hzb⟩, hb⟩ := hB
      exact SimpleGraph.connected_induce_union hC.connected.preconnected
        (F.connected i).preconnected (hDC hz) (hball ⟨⟨z, hz, hzb⟩, hb⟩) hzb

private theorem pocket_avoids_portals {H : SimpleGraph V}
    {M : RailLinkage (H ⊔ crossPortalEdges left right) left right}
    (hTwo : ∀ i : ι, ∃ j, i ≠ j) (hx : x ∈ M.rail i) (hy : y ∈ M.rail i)
    (hC : ComponentOn (H ⊔ crossPortalEdges left right) ({x, y} : Set V)ᶜ C)
    (hCaway : Disjoint C (M.vertices \ M.rail i)) :
    Disjoint C (railPortals left right) := by
  refine Set.disjoint_left.mpr (fun a haC haPortal => ?_)
  obtain ⟨j, hjPortal⟩ := Set.mem_iUnion.mp haPortal
  have haj := M.railEnds_subset j hjPortal
  have hji : j = i := by
    by_contra hji
    exact Set.disjoint_left.mp hCaway haC
      ⟨M.rail_subset j haj, Set.disjoint_left.mp (M.disjoint hji) haj⟩
  subst j
  obtain ⟨j, hij⟩ := hTwo i
  have hj : left j ∈ M.rail j := M.left_mem j
  have hjnot : left j ∉ M.rail i := fun h => Set.disjoint_left.mp (M.disjoint hij) h hj
  have hjnotcut : left j ∉ ({x, y} : Set V) := by
    intro he
    rcases Set.mem_insert_iff.mp he with he | he
    · exact hjnot (he.symm ▸ hx)
    · exact hjnot ((Set.mem_singleton_iff.mp he).symm ▸ hy)
  have hne : a ≠ left j := fun h => hjnot (h ▸ haj)
  have hjC : left j ∈ C := hC.closed haC hjnotcut
    (Or.inr ⟨hne, i, j, hij, hjPortal, by simp [railEnds]⟩)
  exact Set.disjoint_left.mp hCaway hjC ⟨M.rail_subset j hj, hjnot⟩

private theorem stationary_contact_of_connected [Finite V]
    {area stationary U : Set V} {s u : V}
    (hs : s ∈ stationary) (hsarea : s ∈ area) (hus : u ∈ U) (hsu : G.Adj s u)
    (hU : (G.induce U).Connected) (hUarea : U ⊆ area \ stationary)
    (hi : L.rail i ⊆ U) (hOthers : ∀ j, j ≠ i → Disjoint U (L.rail j)) :
    s ∈ L.stationaryNeighbours G area stationary i := by
  classical
  have ht : left i ∈ U := hi (L.left_mem i)
  obtain ⟨p⟩ := hU.preconnected ⟨u, hus⟩ ⟨left i, ht⟩
  let q : G.Walk s (left i) := .cons hsu (p.map (SimpleGraph.Embedding.induce U).toHom)
  have through (z : V) (hz : z ∈ q.support) : z = s ∨ z ∈ U := by
    change z ∈ s :: (p.map (SimpleGraph.Embedding.induce U).toHom).support at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · rw [Walk.support_map] at hz
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
      exact Or.inr a.property
  let fs := (Set.toFinite (L.rail i)).toFinset
  have hfs : ∀ z, z ∈ fs ↔ z ∈ L.rail i := fun _ => Set.Finite.mem_toFinset _
  have hex : {z ∈ fs | z ∈ q.support}.Nonempty :=
    ⟨left i, Finset.mem_filter.mpr ⟨(hfs _).mpr (L.left_mem i), q.end_mem_support⟩⟩
  obtain ⟨t, ht, hq, hu⟩ := q.exists_mem_support_forall_mem_support_imp_eq fs hex
  let p₀ := q.takeUntil t hq
  let p₁ : G.Walk s t := p₀.toPath
  refine ⟨hs, t, (hfs _).mp ht, p₁, p₀.bypass_isPath, ?_, ?_⟩
  · intro z hz
    have hzq : z ∈ q.support :=
      q.support_takeUntil_subset_support hq (p₀.support_toPath_subset_support hz)
    rcases through z hzq with rfl | hzu
    · exact hsarea
    · exact (hUarea hzu).1
  · intro z hz hzs hzt hbad
    have hz₀ := p₀.support_toPath_subset_support hz
    have hzq := q.support_takeUntil_subset_support hq hz₀
    have hzU := (through z hzq).resolve_left hzs
    rcases hbad with hzS | hzL
    · exact (hUarea hzU).2 hzS
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzL
      by_cases hji : j = i
      · subst j
        exact hzt (hu z ((hfs _).mpr hj) hz₀)
      · exact Set.disjoint_left.mp (hOthers j hji) hzU hj



/-- Every bridge meeting the linkage has attachments on more than one rail. -/
def StableBridges (L : RailLinkage G left right) : Prop :=
  ∀ (i : ι) (B : L.Bridge), B.attachments.Nonempty → ¬ B.attachments ⊆ L.rail i

/-- Local bridge normalisation in the host. The section has no exits
except at its portals, and the original linkage has at most four
stationary neighbours for each moving rail. -/
theorem normalise_section [Finite V] (input : KNTWbdtw_2_1)
    (hG : IsSevenConnected G) {area stationary : Set V}
    (L : RailLinkage (railSection G (area \ stationary)) left right)
    (hTwo : ∀ i : ι, ∃ j, i ≠ j)
    (hExit : ∀ ⦃u v⦄, u ∈ area \ stationary → u ∉ railPortals left right →
      G.Adj u v → v ∈ area)
    (hStationary : ∀ i, (L.stationaryNeighbours G area stationary i).ncard ≤ 4) :
    ∃ M : RailLinkage (railSection G (area \ stationary)) left right,
      M.StableBridges := by
  classical
  let active := area \ stationary
  let H := railSection G active
  let A := H ⊔ crossPortalEdges left right
  let L₀ : RailLinkage A left right := L.mapLe le_sup_left
  have LInside (j : ι) : L.rail j ⊆ active := walk_in_section (A := H)
    (fun {_ _} h => ⟨h.1, h.2.1⟩) (L.advances j) (L.path j)
  have allAdj ⦃u v : V⦄ (e : A.Adj u v) : u ∈ active ∧ v ∈ active := by
    rcases e with h | ⟨_, i, j, _, hi, hj⟩
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨LInside i (L.railEnds_subset i hi), LInside j (L.railEnds_subset j hj)⟩
  obtain ⟨M, reroutes, pockets⟩ := input L₀
  obtain ⟨F⟩ := L₀.footprints_of_proper_reroutes reroutes
  refine ⟨M.removePortalEdges, ?_⟩
  intro i B hB hUnstable
  let B' := M.addBridge B
  have hB' : B'.attachments.Nonempty := by simpa [B', M.addedBridge_contacts] using hB
  have hBi' : B'.attachments ⊆ M.rail i := by
    simpa [B', M.addedBridge_contacts] using hUnstable
  obtain ⟨x, y, C, hx, hy, hC, hMeet, hAway⟩ := pockets i B' hBi'
  have hCinside : C ⊆ active := by
    obtain ⟨u, hu, huB⟩ := hMeet
    exact component_stays_inside hC (by intro _ _ h; exact (allAdj h).2)
      ⟨u, hu, bridge_inside allAdj B' hB' huB⟩
  have hNoPortal := pocket_avoids_portals hTwo hx hy hC hAway
  have hUarea : C ∪ F.used i ⊆ active := by
    refine union_subset hCinside ?_
    apply connected_subset_of_closed (F.connected i)
    · exact ⟨left i, F.initial i (L₀.left_mem i), LInside i (L.left_mem i)⟩
    · intro _ _ _ _ h
      exact (allAdj h).2
  have hasOldRail (j : ι) : L.rail j ⊆ F.used j := by
    simpa [L₀] using F.initial j
  have hOther (j : ι) (hj : j ≠ i) : Disjoint (C ∪ F.used i) (L.rail j) := by
    apply Disjoint.mono_right (hasOldRail j)
    rw [Set.disjoint_union_left]
    exact ⟨footprints_disjoint_pocket F hx hy hC hAway j hj, F.disjoint hj.symm⟩
  have hUconnected : (G.induce (C ∪ F.used i)).Connected := by
    apply (pocket_connected_to_rail F hx hy hC B' hMeet hB' hBi').mono
    rintro ⟨u, hu⟩ ⟨v, hv⟩ (h | ⟨_, j, k, hjk, huj, hvk⟩)
    · exact h.2.2
    · by_cases hji : j = i
      · subst j
        exact (Set.disjoint_left.mp (hOther k hjk.symm) hv (L.railEnds_subset k hvk)).elim
      · exact (Set.disjoint_left.mp (hOther j hji) hu (L.railEnds_subset j huj)).elim
  let T := stationary ∩ railNeighbours G C
  have hTsub : T ⊆ L.stationaryNeighbours G area stationary i := by
    rintro s ⟨hs, u, hu, hus⟩
    have hsarea := hExit (hCinside hu) (Set.disjoint_left.mp hNoPortal hu) hus
    exact stationary_contact_of_connected hs hsarea (Or.inl hu) hus.symm hUconnected
      hUarea ((hasOldRail i).trans subset_union_right) hOther
  let E : Set V := {x, y}
  let D := (C ∪ (E ∪ T))ᶜ
  have hOutside : D.Nonempty := by
    obtain ⟨j, hij⟩ := hTwo i
    have hLj := M.left_mem j
    have hnoti : left j ∉ M.rail i := fun hm => Set.disjoint_left.mp (M.disjoint hij) hm hLj
    refine ⟨left j, ?_⟩
    rintro (h | h | h)
    · exact Set.disjoint_left.mp hAway h ⟨M.rail_subset j hLj, hnoti⟩
    · rcases Set.mem_insert_iff.mp h with h | h
      · exact hnoti (h.symm ▸ hx)
      · exact hnoti ((Set.mem_singleton_iff.mp h).symm ▸ hy)
    · exact (LInside j (L.left_mem j)).2 h.1
  have hE : E.ncard ≤ 2 := by
    have := Set.ncard_insert_le x ({y} : Set V)
    simpa [E] using this
  have hFive : 5 ≤ T.ncard := by
    apply five_stationary_neighbours_of_pocket hG
      (A := C) (B := D) (S := T) (E := E)
    · exact hMeet.mono inter_subset_left
    · exact hOutside
    · exact Set.disjoint_left.mpr (fun u hu hv => hv (Or.inl hu))
    · intro u hu v hv huv
      have hvArea := hExit (hCinside hu) (Set.disjoint_left.mp hNoPortal hu) huv
      by_cases hvS : v ∈ stationary
      · exact hv (Or.inr (Or.inr ⟨hvS, u, hu, huv⟩))
      · have ha : A.Adj u v := Or.inl ⟨hCinside hu, ⟨hvArea, hvS⟩, huv⟩
        exact hv (Or.inl (hC.closed hu (fun he => hv (Or.inr (Or.inl he))) ha))
    · intro v hv
      by_contra hn
      exact hv (Or.inr (fun hc => hc.elim (fun hvC => hv (Or.inl hvC)) hn))
    · exact hE
  have hT := (Set.ncard_le_ncard hTsub).trans (hStationary i)
  omega

end RailLinkage


namespace RailLinkage

/-- Amalgamating fine sections preserves bridge stability when their
intersections consist of rail vertices and each fine rail is the
restriction of its coarser counterpart. -/
theorem stableBridges_of_refinement {σ : Type} (L : RailLinkage G left right)
    {area : σ → Set V} {near far : σ → ι → V}
    (fine : ∀ k, RailLinkage (railSection G (area k)) (near k) (far k))
    (hCover : ∀ ⦃u v⦄, G.Adj u v → ∃ k, u ∈ area k ∧ v ∈ area k)
    (hOverlap : ∀ ⦃k l⦄, k ≠ l → area k ∩ area l ⊆ L.vertices)
    (hRail : ∀ k i, (fine k).rail i = L.rail i ∩ area k)
    (hEdges : ∀ k i, ((fine k).path i).edgeSet ⊆ (L.path i).edgeSet)
    (hFine : ∀ k, (fine k).StableBridges) : L.StableBridges := by
  classical
  have hVertices (k : σ) : (fine k).vertices = L.vertices ∩ area k := by
    ext z
    change (z ∈ ⋃ i, (fine k).rail i) ↔ (z ∈ ⋃ i, L.rail i) ∧ z ∈ area k
    simp only [hRail, Set.mem_iUnion, Set.mem_inter_iff]
    exact exists_and_right
  intro i B hB hBi
  cases B with
  | edge u v huv hu hv he =>
      obtain ⟨k, huk, hvk⟩ := hCover huv
      let B' : (fine k).Bridge := .edge u v ⟨huk, hvk, huv⟩
        ((hVertices k).symm ▸ ⟨hu, huk⟩) ((hVertices k).symm ▸ ⟨hv, hvk⟩)
        (fun j hj => he j (hEdges k j hj))
      have hBe : B'.attachments.Nonempty := ⟨u, by simp [B', Bridge.attachments]⟩
      apply hFine k i B' hBe
      intro z hz
      have hzArea : z ∈ area k := by
        change z ∈ ({u, v} : Set V) at hz
        rcases Set.mem_insert_iff.mp hz with rfl | h
        · exact huk
        · exact (Set.mem_singleton_iff.mp h).symm ▸ hvk
      exact hRail k i ▸ ⟨hBi hz, hzArea⟩
  | component C hC =>
      obtain ⟨z, ⟨u, hu, huz⟩, hz⟩ := hB
      obtain ⟨k, huk, hzk⟩ := hCover huz
      have belongs (v : V) (hv : v ∈ C) (hvArea : v ∈ area k)
          (w : V) (hvw : G.Adj v w) : w ∈ area k := by
        obtain ⟨l, hvl, hwl⟩ := hCover hvw
        by_cases hkl : k = l
        · simpa [hkl] using hwl
        · exact (hC.subset hv (hOverlap hkl ⟨hvArea, hvl⟩)).elim
      have hCk : C ⊆ area k :=
        (connected_subset_of_closed (C := C ∩ area k) hC.connected ⟨u, hu, hu, huk⟩ (by
          intro v w hv hw hvw
          exact ⟨hw, belongs v hv.1 hv.2 w hvw⟩)).trans inter_subset_right
      let C' : ComponentOn (railSection G (area k)) (fine k).verticesᶜ C := {
        subset := by
          intro v hv hf
          exact hC.subset hv ((hVertices k ▸ hf).1)
        connected := hC.connected.mono (fun v w hvw => ⟨hCk v.2, hCk w.2, hvw⟩)
        closed := by
          intro v w hv hw hvw
          exact hC.closed hv (fun h => hw ((hVertices k).symm ▸ ⟨h, hvw.2.1⟩)) hvw.2.2 }
      let B' : (fine k).Bridge := .component C C'
      have hBe : B'.attachments.Nonempty := ⟨z, ⟨u, hu, ⟨huk, hzk, huz⟩⟩,
        (hVertices k).symm ▸ ⟨hz, hzk⟩⟩
      apply hFine k i B' hBe
      rintro v ⟨⟨w, hw, hwv⟩, hv⟩
      have hv' := hVertices k ▸ hv
      exact hRail k i ▸ ⟨hBi ⟨⟨w, hw, hwv.2.2⟩, hv'.1⟩, hv'.2⟩

end RailLinkage


/-- Bridge stability depends only on the labelled supports and the
edges used by the rails. -/
theorem RailLinkage.stableBridges_of_same_rails {κ : Type} {a b : κ → V}
    (L : RailLinkage G left right) (M : RailLinkage G a b) (e : κ ≃ ι)
    (hRail : ∀ j, M.rail j = L.rail (e j))
    (hEdge : ∀ j, (M.path j).edgeSet = (L.path (e j)).edgeSet)
    (hL : L.StableBridges) : M.StableBridges := by
  have hVertices : M.vertices = L.vertices := by
    ext x
    change (x ∈ ⋃ j, M.rail j) ↔ (x ∈ ⋃ j, L.rail j)
    simp only [hRail, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm j, by simpa using hj⟩
  intro j B hB hBj
  cases B with
  | edge u v hadj hu hv he =>
      let B' : L.Bridge := .edge u v hadj (hVertices ▸ hu) (hVertices ▸ hv)
        (fun i hi => he (e.symm i) (by rw [hEdge, e.apply_symm_apply]; exact hi))
      exact hL (e j) B' hB (hRail j ▸ hBj)
  | component C hC =>
      have hC' : ComponentOn G L.verticesᶜ C := hVertices ▸ hC
      let B' : L.Bridge := .component C hC'
      have hAttach : B'.attachments = railNeighbours G C ∩ M.vertices := by
        change railNeighbours G C ∩ L.vertices = _
        rw [hVertices]
      exact hL (e j) B' (hAttach.symm ▸ hB) (hAttach.symm ▸ hRail j ▸ hBj)

end Paper2
