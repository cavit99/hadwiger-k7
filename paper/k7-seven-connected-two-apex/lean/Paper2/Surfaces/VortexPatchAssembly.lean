module

public import Paper2.Surfaces.LowContactProfiles
import GraphMinor.GM10.TangleLemmas

/-! Assemble the surgery output from drawings of the owned patches.
The numerical contact bound follows from seven-connectivity and the exclusion
of a seven-clique minor. -/

public section

namespace Paper2.Surfaces.VortexEdgePartition

open GraphMinor Surface Set SimpleGraph

/-- Glue the exterior and the vortex-free patches. Core vertices and edges
keep their exterior positions, and the omitted components contribute at
most `291 * 2 ^ a` contacts for the indicated apex bound `a`. -/
theorem cutResult_of_glued_patches
    {V I : Type} [Finite V] [Fintype I] {G : SimpleGraph V}
    {s : SurfaceKind} [T2Space s.Space] {A₀ : Set V}
    (P : VortexEdgePartition (delete G A₀) I) {T : HostTangle G} {k b h : ℕ}
    (hCuts : ∀ i, ((P.cuts i).keep ∩ (P.cuts i).drop).ncard ≤ k)
    (cells : ∀ i, SmallCellCover (P.cuts i))
    (hSeven : IsSevenConnected G) (hFree : ¬ HasK7Minor G) (hHeight : 4 ≤ h)
    (position : P.retained ↪ s.Space) (regions : Option I → Set s.Space)
    (hRegions : Pairwise (fun i j => Disjoint (regions i) (regions j)))
    (D : ∀ i, LabelledDrawing s
      (fun (x : P.patchVertices i)
        (e : {e : ((delete G A₀).induce P.retained).edgeSet // P.owner e = i}) =>
        x.val ∈ e.val.val))
    (hPosition : ∀ i (x : P.patchVertices i), ((D i).vertex x).val = position x.val)
    (hEdges : ∀ i e, ((D i).edge e).val ⊆ regions i)
    (hVertices : ∀ i x, position x ∈ regions i → x ∈ P.patchVertices i)
    (Q : LiteralDrawing G s)
    (incl : Q.graph →g (delete G A₀).induce P.retained)
    (hLabels : ∀ x, (incl x).val.val = x.val)
    (hCoreVertices : ∀ x, position (incl x) = (Q.drawing.vertex x).val)
    (hCoreExterior : ∀ x y (_ : Q.graph.Adj x y),
      P.exterior.Adj (incl x).val (incl y).val)
    (hCoreEdges : ∀ x y (hxy : Q.graph.Adj x y),
      ∀ ho : P.owner ⟨s(incl x,incl y),incl.map_adj hxy⟩ = none,
        ((D none).edge ⟨⟨s(incl x,incl y),incl.map_adj hxy⟩,ho⟩).val =
          (Q.drawing.edge ⟨s(x,y),hxy⟩).val)
    (hConn : Q.graph.Connected) (hCellular : Q.drawing.drawing.IsTwoCell)
    (τ : RespectfulTangle Q.drawing.drawing) (hOrder : h ≤ τ.order)
    (hConformal : Q.Conformal T A₀ τ)
    (major : Set V) (hMajor : major ⊆ A₀) (hMajorCard : major.ncard ≤ if s = .sphere then 2 else 0)
    (designated : Set (Set s.Space)) (hFaces : designated ⊆ Q.drawing.drawing.R)
    (hFacesCard : designated.ncard ≤ b) (hOutside : Q.IncidenceOutsideFaces major designated) :
    Nonempty (VortexCutResult T s A₀ (A₀.ncard + Fintype.card I * k)
      (291 * 2 ^ (A₀.ncard + Fintype.card I * k)) b h) := by
  obtain ⟨F,hFV,hFE⟩ := P.glue_retained position regions hRegions D hPosition hEdges hVertices
  have hCoreSub : Q.vertices ⊆ P.hostRetained := by
    intro x hx
    exact ⟨(incl ⟨x,hx⟩).val,(incl ⟨x,hx⟩).property,hLabels ⟨x,hx⟩⟩
  have hNum : τ.order ≤ Q.drawing.drawing.V.ncard := τ.tangle.order_le_ncard_vertexSet
  have hCard : Q.drawing.drawing.V.ncard = Q.vertices.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_congr Q.drawing.vertex.symm
  have hW : 4 ≤ P.hostRetained.ncard :=
    hHeight.trans (hOrder.trans ((hCard ▸ hNum).trans (ncard_le_ncard hCoreSub)))
  have hCount := (P.host_omitted_count_of_sevenConnected hSeven hFree hW cells).trans
    (Nat.mul_le_mul_left 97 (Nat.pow_le_pow_right (by decide) (P.hostCut_card hCuts)))
  change Nonempty (VortexCutResult T s A₀ (A₀.ncard + Fintype.card I * k)
    ((3 * 97) * 2 ^ (A₀.ncard + Fintype.card I * k)) b h)
  rw [Nat.mul_assoc]
  refine P.cutResult_of_retained hCuts cells hCount F Q incl hLabels
    (fun x => (hFV (incl x)).trans (hCoreVertices x)) ?_ hConn hCellular τ hOrder hConformal
    major hMajor hMajorCard designated hFaces hFacesCard hOutside
  intro x y hxy
  let e : ((delete G A₀).induce P.retained).edgeSet := ⟨s(incl x,incl y),incl.map_adj hxy⟩
  have ho : P.owner e = none := (P.owner_eq_iff e none).mpr (hCoreExterior x y hxy)
  exact (hFE e none ho).trans (hCoreEdges x y hxy ho)

end Paper2.Surfaces.VortexEdgePartition
