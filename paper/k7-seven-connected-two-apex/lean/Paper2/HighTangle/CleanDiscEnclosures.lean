module

public import Paper2.HighTangle.CleanDisc
public import Paper2.HighTangle.CleanDiscCopies
import GraphMinor.GM11.Separate
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface SimpleGraph Set Topology

variable {S : Type} [TopologicalSpace S]

/-- Different arcs between two vertices of a circle put their respective
interior points in different components after the ends are removed. -/
theorem pairs_cross_on_arc_union {F P Q : Set S} {a b c d : S}
    (hU : F = P ∪ Q) (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∩ Q = {a, c})
    (hb : b ∈ P) (hd : d ∈ Q) (hac : a ≠ c) (hab : a ≠ b) (had : a ≠ d)
    (hcb : c ≠ b) (hcd : c ≠ d) : PairsCrossOn F a c b d := by
  have hbNot : b ∉ ({a, c} : Set S) := fun h => h.elim hab.symm hcb.symm
  have hdNot : d ∉ ({a, c} : Set S) := fun h => h.elim had.symm hcd.symm
  have hbQ : b ∉ Q := fun h => hbNot (hPQ ▸ (show b ∈ P ∩ Q from ⟨hb, h⟩))
  have hdP : d ∉ P := fun h => hdNot (hPQ ▸ (show d ∈ P ∩ Q from ⟨h, hd⟩))
  have hbd : b ≠ d := fun h => hbQ (h.symm ▸ hd)
  have hbF : b ∈ F := hU.symm ▸ (show b ∈ P ∪ Q from Or.inl hb)
  have hdF : d ∈ F := hU.symm ▸ (show d ∈ P ∪ Q from Or.inr hd)
  have hend : ({a, c} : Set S) ⊆ F := by
    rw [hU, ← hPQ]
    exact fun _ h => Or.inl h.1
  refine ⟨hend (mem_insert _ _), hbF, hend (mem_insert_of_mem _ rfl), hdF,
    hac, hbd, hab, had, hcb, hcd, ?_⟩
  let X := connectedComponentIn (F \ {a, c}) b
  have hbX : b ∈ X := mem_connectedComponentIn ⟨hbF, hbNot⟩
  intro he
  have hdX : d ∈ X := by
    change d ∈ connectedComponentIn (F \ {a, c}) b
    rw [he]
    exact mem_connectedComponentIn ⟨hdF, hdNot⟩
  have hX : X ⊆ F \ {a, c} := connectedComponentIn_subset _ _
  have hU' : X ⊆ P ∪ Q := fun _ h => hU ▸ (hX h).1
  have hMeet : X ∩ (P ∩ Q) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hxX, hxPQ⟩
    exact (hX hxX).2 (hPQ ▸ hxPQ)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (show IsPreconnected X from isPreconnected_connectedComponentIn) P Q hP hQ hU' hMeet with h | h
  · exact hdP (h hdX)
  · exact hbQ (h hbX)

private theorem GraphWalk.vertex_incident_with_walk_edge {D : Drawing S} {a b : S}
    (W : GraphWalk D.toGraph a b) (hW : 0 < W.length) {x : S} (hx : x ∈ W.support) :
    ∃ e ∈ W.edges, x ∈ closure e := by
  induction W with
  | nil => exact (Nat.lt_irrefl 0 hW).elim
  | @cons u v w e h W ih =>
    rcases List.mem_cons.1 hx with rfl | htail
    · refine ⟨e, List.mem_cons_self, ?_⟩
      exact (show x ∈ closure e ∩ D.V from h.2.2.2.symm ▸ mem_insert _ _).1
    · by_cases hp : 0 < W.length
      · obtain ⟨f, hf, hxf⟩ := ih hp htail
        exact ⟨f, List.mem_cons_of_mem _ hf, hxf⟩
      · cases W with
        | nil _ =>
          have hxv : x = v := List.mem_singleton.1 htail
          subst x
          exact ⟨e, List.mem_cons_self,
            (show v ∈ closure e ∩ D.V from h.2.2.2.symm ▸ mem_insert_of_mem _ rfl).1⟩
        | cons _ _ => exact (hp (by simp)).elim

/-- A circuit has no isolated vertices, so its edge closures cover its
entire point set. -/
theorem circuit_eq_union_edgeClosures {D : Drawing S} (hD : D.IsCircuit) :
    D.U = ⋃ e ∈ D.E, closure e := by
  obtain ⟨_, W, _, hW, hV, hE⟩ := hD
  rw [D.U_eq]
  apply union_eq_right.2
  intro x hx
  have hx' : x ∈ {v | v ∈ W.support} := hV ▸ hx
  obtain ⟨e, he, hxe⟩ := GraphWalk.vertex_incident_with_walk_edge W hW hx'
  exact mem_iUnion₂.2 ⟨e, hE.symm ▸ (show e ∈ {f | f ∈ W.edges} from he), hxe⟩

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- Convert the boundary circuits of planted copies to literal core-edge
labels and select an unlabelled copy. -/
theorem SphericalCut.some_unlabelled_circuit_copy (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {b : ℕ} (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (hclear : ∀ a ∈ cut.major, cut.apexNeighbours C.drawing a = ∅)
    (R : Fin (b + 1) → Drawing SphereSpace) (hR : ∀ i, (R i).IsCircuit ∧ (R i).IsSubdrawing C.drawing)
    (Δ : Fin (b + 1) → Set SphereSpace) (hΔ : ∀ i, IsClosedDisc (Δ i))
    (hfront : ∀ i, frontier (Δ i) = (R i).U)
    (hdisjoint : Pairwise fun i j => Disjoint (Δ i) (Δ j)) :
    ∃ i, (∀ f ∈ C.designated, Disjoint (Δ i) f) ∧
      ∀ x : cut.vertices, (cut.drawing.vertex x).val ∈ interior (Δ i) →
        ∀ a ∈ cut.apices, ¬ G.Adj x.val a := by
  let B (i : Fin (b + 1)) : Set cut.coreGraph.edgeSet :=
    {e | (cut.coreDrawing.edge e).val ∈ (R i).E}
  apply cut.some_unlabelled_copy C hclear Δ hΔ B
  · intro i e he
    exact (hR i).2.2 he
  · intro i
    rw [hfront i, circuit_eq_union_edgeClosures (hR i).1]
    ext p
    constructor
    · intro hp
      obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
      let e' : cut.coreDrawing.drawing.E := ⟨e, C.subdrawing.2 ((hR i).2.2 he)⟩
      obtain ⟨f, hf⟩ := cut.coreDrawing.edge.surjective e'
      have heq : (cut.coreDrawing.edge f).val = e := congrArg Subtype.val hf
      have hfB : f ∈ B i := by
        change (cut.coreDrawing.edge f).val ∈ (R i).E
        rw [heq]
        exact he
      exact mem_iUnion₂.2 ⟨f, hfB, heq.symm ▸ hpe⟩
    · intro hp
      obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion₂.2 ⟨(cut.coreDrawing.edge e).val, he, hpe⟩
  · exact hdisjoint

/-- Use the inside and outside connections of each drawn copy to select
its working disc before applying the clean-copy count. -/
theorem SphericalCut.some_unlabelled_enclosure (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {b : ℕ} (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (hclear : ∀ a ∈ cut.major, cut.apexNeighbours C.drawing a = ∅)
    (R : Fin (b + 1) → Drawing SphereSpace) (hR : ∀ i, (R i).IsCircuit ∧ (R i).IsSubdrawing C.drawing)
    (inside outside : Fin (b + 1) → Set SphereSpace)
    (hIn : ∀ i, IsPreconnected (inside i) ∧ Disjoint (inside i) (R i).U)
    (hOut : ∀ i, IsPreconnected (outside i) ∧ Disjoint (outside i) (R i).U)
    (hother : ∀ ⦃i j⦄, i ≠ j → (R j).U ⊆ outside i)
    (hcross : ∀ i, ∃ (P Q : Set SphereSpace) (a c d e : SphereSpace),
      IsCompact P ∧ IsCompact Q ∧ IsConnected P ∧ IsConnected Q ∧
      P \ (R i).U ⊆ inside i ∧ Q \ (R i).U ⊆ outside i ∧ Disjoint P Q ∧
      a ∈ P ∧ c ∈ P ∧ d ∈ Q ∧ e ∈ Q ∧ PairsCrossOn (R i).U a c d e) :
    ∃ (i : Fin (b + 1)) (Δ : Set SphereSpace), IsClosedDisc Δ ∧ frontier Δ = (R i).U ∧
      inside i ⊆ interior Δ ∧ (∀ f ∈ C.designated, Disjoint Δ f) ∧
      ∀ x : cut.vertices, (cut.drawing.vertex x).val ∈ interior Δ →
        ∀ a ∈ cut.apices, ¬ G.Adj x.val a := by
  classical
  have hasDisc (i : Fin (b + 1)) : ∃ Δ : Set SphereSpace,
      IsClosedDisc Δ ∧ frontier Δ = (R i).U ∧ inside i ⊆ interior Δ ∧ Disjoint Δ (outside i) := by
    obtain ⟨P, Q, a, c, d, e, hp, hq, hpc, hqc, hpIn, hqOut, hpq, ha, hc, hd, he, hAlt⟩ := hcross i
    exact enclosing_disc_of_alternating_paths sphereSpace_isClosedSurface sphereSpace_isSphere
      (GM11.IsCircuit.isOArc_U (hR i).1) (hIn i).1 (hOut i).1 (hIn i).2 (hOut i).2
      hp hq hpc hqc hpIn hqOut hpq ha hc hd he hAlt
  choose Δ hΔ hfront hinside hOutside using hasDisc
  have hne (i : Fin (b + 1)) : (R i).U.Nonempty := by
    obtain ⟨_, _, a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAlt⟩ := hcross i
    exact ⟨a, hAlt.1⟩
  have hd := disjoint_discs_of_distinct_exteriors Δ (fun i => (R i).U) outside hΔ hfront hne hOutside hother
  obtain ⟨i, hfaces, hclean⟩ := cut.some_unlabelled_circuit_copy C hclear R hR Δ hΔ hfront hd
  exact ⟨i, Δ i, hΔ i, hfront i, hinside i, hfaces, hclean⟩

end Paper2.HighTangle
