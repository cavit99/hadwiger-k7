module

public import Paper2.Surfaces.ArrangementCore
public import Paper2.Surfaces.ProjectiveCoreConformality

/-! The cleared literal core retains conformity with the host tangle. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation.Placed

open GraphMinor SimpleGraph Set Surface Topology GM11 GM14

variable {V I : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  (P : S.Placed ordinary s)

/-- Clear the outer zones of a localised arrangement while preserving
conformity through its original linked-cell minor representation. -/
theorem exists_conformal_literal_cleared_drawing [T2Space s.Space] [ConnectedSpace s.Space]
    {J K : Type} [Fintype K] {major : Set V} (hS : IsClosedSurface s.Space)
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order)
    (M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A) P.drawing.drawing)
    (hRoot : ∀ x : P.vertices, x.val ∈ M.bag (P.drawing.vertex x))
    (hOwner : ∀ e : P.Edge, M.edge (P.drawing.edge e) ∈ (S.society (P.owner e)).edgeSet)
    {T : HostTangle G} (hConformal : M.ConformalWithHost T τ)
    (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    {outer z : K → Set s.Space} {γ : ℕ} {d : Set s.Space → Set s.Space → ℕ}
    (hMetric : HasTangleMetric P.drawing.drawing τ.order τ.orientation d)
    (hZones : ∀ k, IsLambdaZoneAround P.drawing.drawing d γ (z k) (outer k))
    (hDisjoint : Pairwise fun i j => Disjoint (closure (outer i)) (closure (outer j)))
    (hBudget : 2 ≤ τ.order - (4*γ+2)*Fintype.card K)
    (hNest : ∀ j, ∃ k, inner j ⊆ outer k)
    (hVortices : ∀ i ∉ ordinary, ∃ k, P.disc i ⊆ outer k) :
    ∃ (Q : LiteralDrawing G s) (τ' : RespectfulTangle Q.drawing.drawing),
      Q.drawing.drawing = P.drawing.drawing.interSet (univ \ ⋃ k, outer k) ∧
      τ'.order = τ.order - (4*γ+2)*Fintype.card K ∧
      Q.graph.Connected ∧ Q.drawing.drawing.IsTwoCell ∧ Disjoint Q.vertices A ∧
      range outer ⊆ Q.drawing.drawing.R ∧ Q.IncidenceOutsideFaces major (range outer) ∧
      Q.Conformal T A τ' ∧
      (∀ x : Q.vertices, x.val ∈ P.vertices ∧ (Q.drawing.vertex x).val = P.point x.val) ∧
      ∀ e : Q.graph.edgeSet, ∃ f : P.Edge, (P.drawing.edge f).val = (Q.drawing.edge e).val ∧
        Sym2.map Subtype.val e.val = s((P.graph.left f).val,(P.graph.right f).val) := by
  classical
  obtain ⟨Q,τ',hQ,hτ',hConnected,hCellular,hDis,hRegions,hInc,hVertices,hLabels,hRestrict⟩ :=
    P.exists_respectful_literal_cleared_drawing hS hConn hMajor hMajorA τ hOrder
      inner hFit hMetric hZones hDisjoint (by omega) hNest hVortices
  have hSub : Q.drawing.drawing.IsSubdrawing P.drawing.drawing := by
    rw [hQ]
    exact interSet_isSub
  have hOuterFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ k ∈ (Finset.univ : Finset K), P.disc i ⊆ outer k := by
    intro a ha i hi
    obtain ⟨j,hj⟩ := hFit a ha i hi
    obtain ⟨k,hk⟩ := hNest j
    exact ⟨k,Finset.mem_univ _,hj.trans hk⟩
  have hDraw : drawingOutsideZones P.drawing.drawing outer Finset.univ = Q.drawing.drawing := by
    rw [hQ]
    simp [drawingOutsideZones]
  refine ⟨Q,τ',hQ,hτ',hConnected,hCellular,hDis,hRegions,hInc,?_,hVertices,hLabels⟩
  apply P.toLinkedDrawing.conformal_of_surviving_labels M Q hSub τ τ' hConformal
    (hτ'.symm ▸ Nat.sub_le _ _) (hτ'.symm ▸ hBudget) hLabels ?_ hRestrict
  intro e he
  exact P.literal_representatives_outside_localisation M hRoot hOwner hConn hMajor hMajorA
    τ hOrder Finset.univ outer hOuterFit e (hDraw.symm ▸ he)

end Paper2.Surfaces.ApexSegregation.Placed
