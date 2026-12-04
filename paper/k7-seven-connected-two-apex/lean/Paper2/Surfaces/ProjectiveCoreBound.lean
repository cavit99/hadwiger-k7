module

public import Paper2.Surfaces.ProjectiveCoreMetric
public import Paper2.Surfaces.ProjectiveCoreRootInput
public import Paper2.Surfaces.ProjectiveK6
public import Paper2.Surfaces.ProjectivePacking
public import Paper2.Surfaces.ProjectiveRootZones
public import Paper2.Surfaces.ProjectiveRootedAnnulus
import Paper2.Surfaces.ProjectiveCharts
import GraphMinor.GM12.Section77

/-! The order estimate for the projective component retained by vortex
surgery, using rooted linkage in the concentric zones. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM12 GM14 Set SimpleGraph

/-- The geometry of the nested zones gives the separator and radius
conditions needed for projective packing as well as its rim for routing. -/
theorem SimpleDrawing.projective_core_zones {V : Type} {F : SimpleGraph V}
    (D : SimpleDrawing .projective F) {θ d₀ : ℕ}
    {T : Set (Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space) ×
      Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space))}
    {d : Set SurfaceKind.projective.Space → Set SurfaceKind.projective.Space → ℕ}
    (hθ : d₀ + 116 ≤ θ) (hd₀ : 1 ≤ d₀) (hMetric : HasTangleMetric D.drawing θ T d)
    (c : V) (Y : Set V) (hY : ∀ x ∈ Y, d {(D.vertex x).val} {(D.vertex c).val} ≤ d₀) :
    ∃ (C : Fin 17 → Drawing SurfaceKind.projective.Space)
      (Λ : Fin 17 → Set SurfaceKind.projective.Space),
      (∀ i, (C i).IsSubdrawing D.drawing ∧ (C i).IsCircuit ∧
        subBd (closure (Λ i)) = (C i).U ∧ closure (Λ i) \ subBd (closure (Λ i)) = Λ i ∧
        IsLambdaZoneAround D.drawing d (d₀ + 3 + 7 * i.val) {(D.vertex c).val} (Λ i) ∧
        ∀ x ∈ D.drawing.A, d {(D.vertex c).val} x ≤ d₀ + 7 * i.val → x ⊆ Λ i) ∧
      (∀ i j, i < j → closure (Λ i) ⊆ Λ j) ∧
      Pairwise (fun i j => Disjoint (C i).V (C j).V) ∧
      let Z : Set V := {x | (D.vertex x).val ∈ closure (Λ 16)}
      let rim : Set V := {x | (D.vertex x).val ∈ (C 16).V}
      Y ⊆ Z ∧
        (∀ x ∈ Z \ rim, ∀ y ∉ Z, ¬ F.Adj x y) ∧
        (∀ x ∈ Z, d {(D.vertex x).val} {(D.vertex c).val} ≤ d₀ + 115) := by
  have : ConnectedSpace SurfaceKind.projective.Space :=
    inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide)))
  let hS := ProjectiveCharts.projective_isClosedSurface
  have hAtom (x : V) : ({(D.vertex x).val} : Set SurfaceKind.projective.Space) ∈ D.drawing.A :=
    Or.inl (Or.inl ⟨_,(D.vertex x).property,rfl⟩)
  obtain ⟨C,Λ,hC,hNest,hDisjoint⟩ := exists_root_linkage_zones hS hθ hd₀ (hAtom c) hMetric
  have hZone := (hC 16).2.2.2.2.1
  obtain ⟨_,hSymm,_,_,_⟩ := D.vertex_metric_properties hS (by omega) hMetric
  refine ⟨C,Λ,hC,hNest,hDisjoint,?_,?_,?_⟩
  · intro x hx
    apply subset_closure
    have hEq : d {(D.vertex c).val} {(D.vertex x).val} =
        d {(D.vertex x).val} {(D.vertex c).val} := hSymm c x
    have hIn := (hC 16).2.2.2.2.2 _ (hAtom x) (by
      rw [hEq]
      exact (hY x hx).trans (Nat.le_add_right d₀ _))
    exact hIn (mem_singleton _)
  · intro x hx y hy hxy
    apply hy
    apply D.no_edge_leaving_open_zone hZone _ hxy
    rw [← (hC 16).2.2.2.1]
    refine ⟨hx.1,fun h => hx.2 ?_⟩
    rw [← isSubdrawing_U_inter_V (hC 16).1]
    exact ⟨(hC 16).2.2.1 ▸ h,(D.vertex x).property⟩
  · intro x hx
    have hEq : d {(D.vertex x).val} {(D.vertex c).val} =
        d {(D.vertex c).val} {(D.vertex x).val} := hSymm x c
    rw [hEq]
    have hDist := hZone.dist_le _ (hAtom x) (singleton_subset_iff.mpr hx)
    norm_num at hDist ⊢
    omega

/-- A numerical bound for the order of a retained projective core, using
the rooted linkage within the seventeen concentric zones. -/
theorem projective_retained_order_bound
    (hRootedMinor : DT2014RootedMinor)
    (hEuler : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      SimpleDrawing .projective G → edgeCount G ≤ 3 * order V)
    (hAnnulus : AnnulusRerouting) :
    ∃ limit : ℕ → ℕ → ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {T : HostTangle G} {A₀ : Set V} {a u b h : ℕ}, IsSevenConnected G → ¬ HasK7Minor G →
      VortexCutResult T .projective A₀ a u b h → h < limit a u := by
  classical
  have : ConnectedSpace SurfaceKind.projective.Space :=
    inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide)))
  let hS := ProjectiveCharts.projective_isClosedSurface
  obtain ⟨η,hRoot⟩ := hRootedMinor (clique 6) .projective
    ProjectiveSquareMesh.projective_has_clique_six_embedding
  obtain ⟨routingThreshold,hRoute⟩ := rooted_five_in_linkage_zones hAnnulus
  let d₀ := max 5 η
  let radius := d₀ + 115
  let bound a u := (5 * a + 7 * (u + 25 * a.choose 2) + 1) * (2 * radius + 4) + 4
  let required := max (d₀ + 116) (routingThreshold + 5 * radius + 8)
  refine ⟨fun a u => max required (bound a u) + 1,?_⟩
  intro V _ G T A₀ a u b h hConn hFree D
  by_contra! hLarge
  have hReq : required ≤ D.respectful.order :=
    (Nat.lt_succ_of_le (le_max_left required (bound a u))).le.trans
      (hLarge.trans D.order_bound)
  have hBound : bound a u < D.respectful.order :=
    (Nat.lt_succ_of_le (le_max_right required (bound a u))).trans_le (hLarge.trans D.order_bound)
  have hThreshold : d₀ + 116 ≤ D.respectful.order := (le_max_left _ _).trans hReq
  have hRouting : routingThreshold + 5 * radius + 8 ≤ D.respectful.order :=
    (le_max_right _ _).trans hReq
  obtain ⟨S,F,P,d,hConnected,hA,hMetric,hNeighbours⟩ := D.exists_retained_metric hS
  let H := G.induce S
  let f : H →g G := ⟨Subtype.val,fun h => h⟩
  let contacts : Set S := Subtype.val ⁻¹' D.contacts
  have hContacts : contacts.ncard ≤ u := by
    have hs : Subtype.val '' contacts ⊆ D.contacts := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    rw [← Set.ncard_image_of_injective contacts Subtype.val_injective]
    exact (Set.ncard_le_ncard hs).trans D.contacts_card
  let dV (x y : S) := d {(F.vertex x).val} {(F.vertex y).val}
  obtain ⟨hZero,hSymm,hTriangle,hEdge,hFar⟩ := F.vertex_metric_properties hS (by omega) hMetric
  have hRange : range f = S := Subtype.range_coe_subtype
  have hOrder := projective_core_order_of_rooted_zones hConnected f Subtype.val_injective dV
    hZero hSymm hTriangle (Nat.le_add_right d₀ 115) (fun {_ _} => hEdge _ _)
    (fun x => by
      obtain ⟨y,hy⟩ := hFar x
      exact ⟨y,hy.trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _)⟩)
    D.A₁ contacts hContacts
    (hRange.symm ▸ hA)
    (minDegree_of_connected hConn) hFree (order := D.respectful.order)
    (by
      intro x hx y hxy
      rcases hNeighbours x.val x.property hx y hxy with hy | hy
      · exact Or.inl ⟨⟨y,hy⟩,hxy,rfl⟩
      · exact Or.inr ⟨hxy,hy⟩)
    (by
      intro R
      obtain ⟨Q,_,_⟩ := F.exists_induced_drawing R
      have hd := hEuler Q
      omega)
    (by
      intro r hr
      let r' : (Set.univ : Set (Fin 6)) ↪ S := ⟨fun i => r i.val,r.injective.comp Subtype.val_injective⟩
      obtain ⟨M,hM⟩ := hRoot F hMetric
        (((le_max_right 5 η).trans (Nat.le_add_right d₀ 116)).trans hThreshold) Set.univ r'
        (fun i j hij => (le_max_right 5 η).trans (hr i.val j.val (fun e => hij (Subtype.ext e))))
      exact ⟨M,fun i => hM ⟨i,mem_univ _⟩⟩)
    (by
      intro c Y hY
      obtain ⟨C,Λ,hC,hNest,hDisjoint,hY',hGuard,hRadius⟩ :=
        F.projective_core_zones hThreshold (Nat.le_trans (by decide) (le_max_left 5 η)) hMetric c Y hY
      refine ⟨{x | (F.vertex x).val ∈ closure (Λ 16)},
        {x | (F.vertex x).val ∈ (C 16).V},hY',hGuard,hRadius,?_⟩
      refine hRoute F hRouting (le_max_left 5 η) hMetric C Λ hC hNest hDisjoint Y ?_
      intro x hx
      have hAtom : ({(F.vertex x).val} : Set SurfaceKind.projective.Space) ∈ F.drawing.A :=
        Or.inl (Or.inl ⟨_,(F.vertex x).property,rfl⟩)
      have hDist : d {(F.vertex c).val} {(F.vertex x).val} ≤ d₀ + 7 * (0 : Fin 17).val := by
        change dV c x ≤ _
        rw [show dV c x = dV x c from hSymm c x]
        exact (hY x hx).trans (Nat.le_add_right d₀ _)
      exact (hC 0).2.2.2.2.2 _ hAtom hDist (mem_singleton _))
  have hChoose := Nat.choose_le_choose 2 D.apices_card
  have hMonotone : bound D.A₁.ncard u ≤ bound a u := by
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ D.apices_card)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hChoose) u))) _
  exact (not_lt_of_ge (hOrder.trans hMonotone)) hBound

end Paper2.Surfaces
