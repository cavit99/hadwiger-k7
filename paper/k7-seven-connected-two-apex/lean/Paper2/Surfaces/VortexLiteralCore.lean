module

public import Paper2.Surfaces.VortexCoreConformality
public import Paper2.Surfaces.VortexCoreConnected
public import Paper2.Surfaces.VortexZoneMetric

/-! The literal respectful core outside a finite family of vortex discs. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor GM11 GM14 Surface Set

/-- Clearing supplied disjoint outer zones produces a literal core with
its inherited orientation, designated faces, and all exterior incidences. -/
theorem exists_literal_core_after_clearing
    {V I : Type} [Finite V] {G : SimpleGraph V} {s : SurfaceKind}
    [T2Space s.Space] [ConnectedSpace s.Space] (hS : IsClosedSurface s.Space)
    {T : HostTangle G} {A₀ major : Set V} (Q : LiteralDrawing G s)
    (hA₀ : Disjoint Q.vertices A₀) (τ : RespectfulTangle Q.drawing.drawing)
    (hConformal : Q.Conformal T A₀ τ) {γ : ℕ}
    {d : Set s.Space → Set s.Space → ℕ}
    (hMetric : HasTangleMetric Q.drawing.drawing τ.order τ.orientation d)
    (J : Finset I) (z Λ : I → Set s.Space)
    (hZones : ∀ i ∈ J, IsLambdaZoneAround Q.drawing.drawing d γ (z i) (Λ i))
    (hDisjoint : Pairwise fun i j => Disjoint (closure (Λ i)) (closure (Λ j)))
    (hOrder : 2 ≤ τ.order - (4*γ+2)*J.card)
    (hInc : Q.IncidenceOutsideFaces major (range fun i : {i // i ∈ J} => Λ i.val)) :
    let Γ := Q.drawing.drawing.interSet (univ \ ⋃ i : {i // i ∈ J}, Λ i.val)
    let R := Q.restrictToSubdrawing Γ interSet_isSub
    ∃ τ' : RespectfulTangle R.drawing.drawing,
      τ'.order = τ.order - (4*γ+2)*J.card ∧ R.graph.Connected ∧ R.Conformal T A₀ τ' ∧
      range (fun i : {i // i ∈ J} => Λ i.val) ⊆ R.drawing.drawing.R ∧
      R.IncidenceOutsideFaces major (range fun i : {i // i ∈ J} => Λ i.val) := by
  let Γ := Q.drawing.drawing.interSet (univ \ ⋃ i : {i // i ∈ J}, Λ i.val)
  let hSub : Γ.IsSubdrawing Q.drawing.drawing := interSet_isSub
  let R := Q.restrictToSubdrawing Γ hSub
  let b := (4*γ+2)*J.card
  have hEq : drawingOutsideZones Q.drawing.drawing Λ J = Γ := by
    unfold drawingOutsideZones Γ
    congr 2
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
    · intro hx
      obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val,i.property,hxi⟩
  obtain ⟨T',d',hMetric',hOrient⟩ := exists_tangle_after_clearing_vortex_zones hS hMetric J z Λ
    hZones hDisjoint (show b < τ.order by omega)
  rw [hEq] at hMetric' hOrient
  let τ' : RespectfulTangle Γ := ⟨τ.order-b,T',hMetric'.1.2.1,hMetric'.1.2.2⟩
  have hZones' (i : {i // i ∈ J}) : IsLambdaZoneAround Q.drawing.drawing d γ (z i.val) (Λ i.val) :=
    hZones i.val i.property
  refine ⟨τ',rfl,?_,?_,?_,?_⟩
  · exact R.drawing.connected_of_cellular_tangle hS hMetric'.1.1 τ'
  · exact Q.conformal_restrictToSubdrawing hSub hA₀ τ τ' hConformal
      (Nat.sub_le _ _) hOrder hOrient
  · rintro _ ⟨i,rfl⟩
    exact zone_mem_regions_of_clear_zones hZones'
      (fun x y hxy => hDisjoint (fun h => hxy (Subtype.ext h))) i
  · exact Q.incidenceOutsideFaces_cleared hZones' hInc

end Paper2.Surfaces
