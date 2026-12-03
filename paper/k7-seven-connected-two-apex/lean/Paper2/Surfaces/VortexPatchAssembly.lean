module

public import Paper2.Surfaces.LowContactProfiles
import GraphMinor.GM10.TangleLemmas

/-! Assemble the surgery output from drawings of the owned patches.
The numerical contact bound follows from seven-connectivity and the exclusion
of a seven-clique minor. -/

public section

namespace Paper2.Surfaces.VortexEdgePartition

open GraphMinor Surface Set SimpleGraph

/-- The kept exterior vertices and the replacement nodes give a single
injective placement. A node shared with the exterior keeps its original
position on the rim. -/
theorem exists_position_of_fitted_patches
    {V I S : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (P : VortexEdgePartition G I) (point : V ↪ S) (disk : I → Set S)
    (hDis : Pairwise fun i j => Disjoint (disk i) (disk j))
    (hInside : ∀ i, (P.cuts i).inside.verts = point ⁻¹' disk i)
    (hRim : ∀ i, (P.cuts i).rim = point ⁻¹' discBd (disk i))
    (hExterior : P.exterior.verts = point ⁻¹' (⋃ i, discInt (disk i))ᶜ)
    (patch : ∀ i, (P.cuts i).nodes ↪ S)
    (hPatch : ∀ i x, patch i x ∈ disk i)
    (hPatchBd : ∀ i x, patch i x ∈ discBd (disk i) ↔ x.val ∈ (P.cuts i).rim)
    (hPatchRim : ∀ i x, x.val ∈ (P.cuts i).rim → patch i x = point x.val) :
    ∃ position : P.retained ↪ S,
      (∀ x : P.patchVertices none, position x.val = point x.val.val) ∧
      (∀ i (x : P.patchVertices (some i)), position x.val = patch i ⟨x.val.val,x.property⟩) ∧
      (∀ x, position x ∉ ⋃ i, discInt (disk i) → x ∈ P.patchVertices none) ∧
      ∀ i x, position x ∈ discInt (disk i) → x ∈ P.patchVertices (some i) := by
  classical
  have hNode (i : I) : (P.cuts i).nodes ⊆ (P.cuts i).inside.verts :=
    (P.cuts i).nodes_keep.trans (sdiff_subset.trans
      ((P.cuts i).shores ▸ subset_union_left))
  have hIdx {i j : I} {x : V} (hi : x ∈ (P.cuts i).nodes) (hj : x ∈ (P.cuts j).nodes) : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (P.disjoint h) (hNode i hi) (hNode j hj)
  let M (x : P.retained) := ∃ i, x.val ∈ (P.cuts i).nodes ∧ x.val ∉ (P.cuts i).rim
  let pos (x : P.retained) := if hx : M x then patch hx.choose ⟨x.val,hx.choose_spec.1⟩ else point x.val
  have hMoved {x : P.retained} (hx : M x) : pos x ∈ discInt (disk hx.choose) := by
    have hPos : pos x = patch hx.choose ⟨x.val,hx.choose_spec.1⟩ := dite_eq_left hx
    rw [hPos]
    exact ⟨hPatch _ _,fun h => hx.choose_spec.2 ((hPatchBd _ _).mp h)⟩
  have hFixed {x : P.retained} (hx : ¬ M x) : pos x = point x.val := dite_eq_right hx
  have hFixedOut {x : P.retained} (hx : ¬ M x) : pos x ∉ ⋃ i, discInt (disk i) := by
    rw [hFixed hx]
    rintro hp
    rcases x.property with hxE | hxN
    · have hxE' : x.val ∈ point ⁻¹' (⋃ i, discInt (disk i))ᶜ := hExterior ▸ hxE.1
      exact hxE' hp
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hxN
      have hRi : x.val ∈ (P.cuts i).rim := by
        by_contra h
        exact hx ⟨i,hi,h⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      by_cases h : i = j
      · subst j
        have hRi' : x.val ∈ point ⁻¹' discBd (disk i) := hRim i ▸ hRi
        exact hj.2 hRi'
      · have hDi : x.val ∈ point ⁻¹' disk i := hInside i ▸ hNode i hi
        exact Set.disjoint_left.mp (hDis h) hDi hj.1
  have hInj : Function.Injective pos := by
    intro x y he
    by_cases hx : M x
    · by_cases hy : M y
      · have hij : hx.choose = hy.choose := by
          by_contra h
          exact Set.disjoint_left.mp (hDis h) (hMoved hx).1 (he.symm ▸ (hMoved hy).1)
        have hEq (i j : I) (h : i = j) (a : (P.cuts i).nodes) :
            patch j (h ▸ a) = patch i a := by
          subst j
          rfl
        have hVal (i j : I) (h : i = j) (a : (P.cuts i).nodes) :
            (h ▸ a : (P.cuts j).nodes).val = a.val := by
          subst j
          rfl
        let a : (P.cuts hx.choose).nodes := ⟨x.val,hx.choose_spec.1⟩
        let b : (P.cuts hy.choose).nodes := ⟨y.val,hy.choose_spec.1⟩
        have hE : patch hx.choose a = patch hy.choose b :=
          (dite_eq_left hx).symm.trans (he.trans (dite_eq_left hy))
        have hAb : (hij ▸ a : (P.cuts hy.choose).nodes) = b :=
          (patch _).injective ((hEq _ _ hij a).trans hE)
        exact Subtype.ext ((hVal _ _ hij a).symm.trans (congrArg Subtype.val hAb))
      · exact (hFixedOut hy (he ▸ mem_iUnion.mpr ⟨hx.choose,hMoved hx⟩)).elim
    · by_cases hy : M y
      · exact (hFixedOut hx (he.symm ▸ mem_iUnion.mpr ⟨hy.choose,hMoved hy⟩)).elim
      · exact Subtype.ext (point.injective ((hFixed hx).symm.trans (he.trans (hFixed hy))))
  refine ⟨⟨pos,hInj⟩,?_,?_,?_,?_⟩
  · intro x
    exact hFixed (fun h => h.choose_spec.2 (P.shared _ ⟨hNode _ h.choose_spec.1,x.property⟩))
  · intro i x
    by_cases h : M x.val
    · have he := hIdx h.choose_spec.1 x.property
      have hEq (j : I) (a : (P.cuts j).nodes) (hj : j = i) (ha : a.val = x.val.val) :
          patch j a = patch i ⟨x.val.val,x.property⟩ := by
        subst j
        exact congrArg (patch i) (Subtype.ext ha)
      exact (dite_eq_left h).trans (hEq _ _ he rfl)
    · have hx : x.val.val ∈ (P.cuts i).rim := by
        by_contra h'
        exact h ⟨i,x.property,h'⟩
      exact (hFixed h).trans (hPatchRim i ⟨x.val.val,x.property⟩ hx).symm
  · intro x hx
    change pos x ∉ ⋃ i, discInt (disk i) at hx
    have h : ¬ M x := fun h => hx (mem_iUnion.mpr ⟨h.choose,hMoved h⟩)
    change x.val ∈ P.exterior.verts
    rw [hExterior]
    change point x.val ∉ ⋃ i, discInt (disk i)
    rw [← hFixed h]
    exact hx
  · intro i x hx
    change pos x ∈ discInt (disk i) at hx
    by_cases h : M x
    · have he : h.choose = i := by
        by_contra hn
        exact Set.disjoint_left.mp (hDis hn) (hMoved h).1 hx.1
      exact he ▸ h.choose_spec.1
    · exact (hFixedOut h (mem_iUnion.mpr ⟨i,hx⟩)).elim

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
