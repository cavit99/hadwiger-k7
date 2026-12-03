module

public import Paper2.Surfaces.Drawings
public import GraphMinor.GM14.Defs
import GraphMinor.GM14.Section9a
import GraphMinor.GM14.Section3
import GraphMinor.GM11.NiceStatements
import GraphMinor.GM11.CitedResults
import GraphMinor.GM14.Section7a
import GraphMinor.GM11.Section6
import GraphMinor.GM16.Section9Zones

/-! The nested projective zones used to localise common-neighbour
linkages in Proposition 3.6. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM11 GM14 GM16 Set SimpleGraph Topology

/-- The seventeen concentric cycle-bounded zones surround the entire
initial ball. Successive radius parameters differ by seven. The last
zone has radius `d₀ + 115`. -/
theorem exists_root_linkage_zones {S : Type} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ d₀ : ℕ} {z : Set S}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hθ : d₀ + 116 ≤ θ) (hd₀ : 1 ≤ d₀) (hz : z ∈ H.A)
    (hMetric : HasTangleMetric H θ T d) :
    ∃ (C : Fin 17 → Drawing S) (Λ : Fin 17 → Set S),
      (∀ i, (C i).IsSubdrawing H ∧ (C i).IsCircuit ∧
        subBd (closure (Λ i)) = (C i).U ∧ closure (Λ i) \ subBd (closure (Λ i)) = Λ i ∧
        IsLambdaZoneAround H d (d₀ + 3 + 7 * i.val) z (Λ i) ∧
        ∀ x ∈ H.A, d z x ≤ d₀ + 7 * i.val → x ⊆ Λ i) ∧
      (∀ i j, i < j → closure (Λ i) ⊆ Λ j) ∧
      Pairwise fun i j => Disjoint (C i).V (C j).V := by
  have hData (i : Fin 17) :
      ∃ (C : Drawing S) (Λ : Set S),
        C.IsSubdrawing H ∧ C.IsCircuit ∧ subBd (closure Λ) = C.U ∧
        closure Λ \ subBd (closure Λ) = Λ ∧
        IsLambdaZoneAround H d (d₀ + 3 + 7 * i.val) z Λ ∧
        ∀ x ∈ H.A, d z x ≤ d₀ + 7 * i.val → x ⊆ Λ := by
    have hi : i.val ≤ 16 := by have := i.isLt; omega
    let κ := d₀ + 1 + 7 * i.val
    have hκ : κ = d₀ + 1 + 7 * i.val := rfl
    obtain ⟨C,Λ,hSub,hCircuit,_,hBd,hDiff,hZone,hBall⟩ :=
      full_of_9_2 hS inferInstance H θ κ T d z hMetric hz (by omega) (by omega)
    refine ⟨C,Λ,hSub,hCircuit,hBd,hBd.symm ▸ hDiff,?_,fun x hx hd => hBall x hx (by omega)⟩
    have hEq : κ + 2 = d₀ + 3 + 7 * i.val := by omega
    exact hEq ▸ hZone
  choose C Λ hC using hData
  have hNest (i j : Fin 17) (hij : i < j) : closure (Λ i) ⊆ Λ j := by
    intro p hp
    obtain ⟨a,ha,hpa⟩ := GraphMinor.GM11.exists_atom H p
    have hZone := (hC i).2.2.2.2.1
    have hDist := hZone.dist_le a ha (zone_atom_subset_closure hZone ha ⟨p,hpa,hp⟩)
    have hlt : i.val < j.val := hij
    exact (hC j).2.2.2.2.2 a ha (by omega) hpa
  refine ⟨C,Λ,hC,hNest,?_⟩
  have hDisj (i j : Fin 17) (hij : i < j) : Disjoint (C i).V (C j).V := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hxi : x ∈ closure (Λ i) := isClosed_closure.frontier_subset
      ((subBd_eq_frontier _).subset ((hC i).2.2.1.symm.subset ((C i).V_subset_U hx)))
    have hyj : x ∈ subBd (closure (Λ j)) := (hC j).2.2.1.symm ▸ (C j).V_subset_U hy
    exact ((hC j).2.2.2.1.symm.subset (hNest i j hij hxi)).2 hyj
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hDisj i j h
  · exact (hDisj j i h).symm

/-- A vertex in the open zone has no neighbour beyond its closed disc.
This also applies to the induced graph on all vertices of the disc,
including boundary vertices whose chords may be drawn outside. -/
theorem SimpleDrawing.no_edge_leaving_open_zone {s : SurfaceKind} [T2Space s.Space]
    {V : Type} {F : SimpleGraph V} (D : SimpleDrawing s F)
    {d : Set s.Space → Set s.Space → ℕ} {r : ℕ} {z Λ : Set s.Space}
    (hΛ : IsLambdaZoneAround D.drawing d r z Λ)
    {x y : V} (hx : (D.vertex x).val ∈ Λ) (hxy : F.Adj x y) :
    (D.vertex y).val ∈ closure Λ := by
  let e : F.edgeSet := ⟨s(x,y),hxy⟩
  let U := (D.edge e).val
  have hX : (D.vertex x).val ∈ closure U :=
    (D.incident x e).mpr (Sym2.mem_mk_left x y)
  have hY : (D.vertex y).val ∈ closure U :=
    (D.incident y e).mpr (Sym2.mem_mk_right x y)
  rcases edge_subset_or_subset_compl_of_zone hΛ (D.edge e).property with hIn | hOut
  · exact closure_mono hIn hY
  · have hOutside : U ⊆ Λᶜ := fun _ hp => (hOut hp).2
    exact ((closure_minimal hOutside hΛ.isOpenDisc.1.isClosed_compl hX) hx).elim


/-- The vertex restriction of a respectful tangle metric gives the
triangle inequality, steps of size at most four along graph edges, and
a vertex at distance at least the order minus two from every start. -/
theorem SimpleDrawing.vertex_metric_properties {s : SurfaceKind} [T2Space s.Space]
    [ConnectedSpace s.Space] {V : Type} {F : SimpleGraph V}
    (D : SimpleDrawing s F) (hS : IsClosedSurface s.Space)
    {θ : ℕ} {T : Set (Hypergraph s.Space (Set s.Space) × Hypergraph s.Space (Set s.Space))}
    {d : Set s.Space → Set s.Space → ℕ}
    (hθ : 2 ≤ θ) (hMetric : HasTangleMetric D.drawing θ T d) :
    let dV (x y : V) := d {(D.vertex x).val} {(D.vertex y).val}
    (∀ x, dV x x = 0) ∧ (∀ x y, dV x y = dV y x) ∧
      (∀ x y z, dV x z ≤ dV x y + dV y z) ∧
      (∀ x y, F.Adj x y → dV x y ≤ 4) ∧ (∀ x, ∃ y, θ ≤ dV x y + 2) := by
  have hAtom (x : V) : ({(D.vertex x).val} : Set s.Space) ∈ D.drawing.A :=
    Or.inl (Or.inl ⟨_,(D.vertex x).property,rfl⟩)
  have hEdgeAtom (e : D.drawing.E) : e.val ∈ D.drawing.A := Or.inl (Or.inr e.property)
  obtain ⟨_,hZero,_,hSymm,hTriangle,_,hEdge⟩ :=
    gm15_theorem_9_1 D.drawing θ T d hS inferInstance hMetric
  refine ⟨fun x => hZero _ (hAtom x),fun x y => hSymm _ (hAtom x) _ (hAtom y),
    fun x y z => hTriangle _ (hAtom x) _ (hAtom y) _ (hAtom z),?_,?_⟩
  · intro x y hxy
    let e := D.edge ⟨s(x,y),hxy⟩
    have hx := hEdge _ (D.vertex x).property _ e.property
      ((D.incident x ⟨s(x,y),hxy⟩).mpr (Sym2.mem_mk_left ..))
    have hy := hEdge _ (D.vertex y).property _ e.property
      ((D.incident y ⟨s(x,y),hxy⟩).mpr (Sym2.mem_mk_right ..))
    have h := hTriangle _ (hAtom x) _ (hEdgeAtom e) _ (hAtom y)
    rw [hSymm e.val (hEdgeAtom e) _ (hAtom y)] at h
    exact h.trans (Nat.add_le_add hx hy)
  · intro x
    have hE : D.drawing.E.Nonempty := edgeSet_nonempty_of_isTangle hMetric.1.2.1 (by omega)
    have hNoEdge : ({(D.vertex x).val} : Set s.Space) ∉ D.drawing.E := fun h =>
      (h.2.1 (mem_singleton _)).2 (D.vertex x).property
    obtain ⟨arc,hArc,hFar⟩ :=
      exists_edge_dist_eq_theta hS inferInstance hMetric hE (hAtom x) (Or.inr hNoEdge)
    let label := D.edge.symm ⟨arc,hArc⟩
    have heq : (D.edge label).val = arc := congrArg Subtype.val (D.edge.apply_symm_apply _)
    obtain ⟨⟨y,w⟩,he⟩ := Sym2.mk_surjective label.val
    have hy : y ∈ label.val := he ▸ Sym2.mem_mk_left ..
    have hye : (D.vertex y).val ∈ closure arc := heq ▸ (D.incident y label).mpr hy
    refine ⟨y,?_⟩
    rw [← hFar]
    exact (hTriangle _ (hAtom x) _ (hAtom y) _ (Or.inl (Or.inr hArc))).trans
      (Nat.add_le_add_left (hEdge _ (D.vertex y).property _ hArc hye) _)

end Paper2.Surfaces
