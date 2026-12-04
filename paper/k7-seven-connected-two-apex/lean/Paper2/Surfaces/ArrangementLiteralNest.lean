module

public import Paper2.Surfaces.ArrangementTorsoCollar
public import Paper2.Surfaces.TWLiteralZone

/-! The cycles of a localised arrangement give a literal nest in the
positioned collar, with precisely their original traces and labels. -/

public section

namespace Paper2.Surfaces.ApexSegregation.Placed

open GraphMinor Surface Set SimpleGraph

variable {V I : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind} [T2Space s.Space]
  {P : S.Placed ordinary s} (F : P.TorsoCrossingDrawing)

omit [Finite V] [T2Space s.Space] in
private theorem position_linked (x : P.vertices) :
    ∃ y : S.torsoVertices ordinary, y.val = x.val ∧ F.drawing.point y = (P.drawing.vertex x).val := by
  obtain ⟨i,_,hi⟩ := (P.vertex_mem x.val).mp x.property
  let y : S.torsoVertices ordinary := ⟨x.val,S.boundary_subset_torsoVertices ordinary i hi⟩
  exact ⟨y,rfl,(F.boundary_position y (mem_iUnion.mpr ⟨i,hi⟩)).trans (P.point_drawn x)⟩

/-- A linked-skeleton circuit outside the apex localisation has its
original traces in the torso. In the collar these traces are edges
outside the distinguished society. -/
theorem TorsoCrossingDrawing.exists_literalCycle_of_collar
    {Γ : Set s.Space} {B : TWVortexCollar s.Space (F.drawing.regionGraph Γ).verts
      (F.drawing.regionGraph Γ).coe}
    (hDisk : B.disk = Γ)
    (hPoint : ∀ x, B.point x = F.drawing.point x.val)
    (hLine : ∀ e, B.line e = F.drawing.line ((F.drawing.regionGraph Γ).hom.mapEdgeSet e.val))
    {J : Type} {major : Set V} (hSeven : IsSevenConnected G)
    (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order) (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    (D : Drawing s.Space) (hSub : D.IsSubdrawing P.drawing.drawing) (hCircuit : D.IsCircuit)
    {Δ : Set s.Space} (hClosed : IsClosedDisc Δ) (hLe : Δ ⊆ Γ)
    (hVortex : B.vortex ⊆ Δ) (hRim : D.U = discBd Δ)
    (hAway : ∀ j, Disjoint D.U (inner j))
    (hVortexAway : Disjoint D.U B.vortex) :
    ∃ C : B.LiteralCycle, C.disk = Δ ∧ B.point '' twWalkVertices C.walk = D.V := by
  let U := F.drawing.regionGraph Γ
  have vertexAt (x : D.V) : ∃ y : U.verts, B.point y = x.val := by
    obtain ⟨p,hp⟩ := P.drawing.vertex.surjective ⟨x.val,hSub.1 x.property⟩
    obtain ⟨y,_,hy⟩ := position_linked F p
    have hPos : F.drawing.point y = x.val := hy.trans (congrArg Subtype.val hp)
    have hyΓ : F.drawing.point y ∈ Γ := by
      rw [hPos]
      exact hLe (discBd_subset _ (hRim ▸ D.V_subset_U x.property))
    exact ⟨⟨y,hyΓ⟩,(hPoint _).trans hPos⟩
  choose vertex hVertex using vertexAt
  have edgeAt (e : D.E) : ∃ g : B.Edge, B.line g = closure e.val ∧
      closure e.val ∩ D.V = {B.point (B.first g),B.point (B.last g)} := by
    obtain ⟨f,hf⟩ := P.drawing.edge.surjective ⟨e.val,hSub.2 e.property⟩
    have hf' : (P.drawing.edge f).val = e.val := congrArg Subtype.val hf
    have hLeft : P.point (P.graph.left f).val ∈ closure e.val := by
      rw [← hf',P.point_drawn]; exact (P.drawing.incident _ _).mpr (Or.inl rfl)
    have hRight : P.point (P.graph.right f).val ∈ closure e.val := by
      rw [← hf',P.point_drawn]; exact (P.drawing.incident _ _).mpr (Or.inr rfl)
    have hOut (j : J) : P.point (P.graph.left f).val ∉ inner j :=
      Set.disjoint_left.mp (hAway j) (D.closure_subset_U e.property hLeft)
    have hArc : F.drawing.line (P.torsoOrdinaryEdge f) = closure e.val := by
      rw [TorsoCrossingDrawing.preserves_exterior_arc P F hSeven hMajor hMajorA τ hOrder inner hFit f
        (Sym2.mem_mk_left _ _) hOut,hf']
    have hInside : F.drawing.line (P.torsoOrdinaryEdge f) ⊆ Γ := by
      rw [hArc]
      exact (D.closure_subset_U e.property).trans (hRim.symm ▸ (discBd_subset _).trans hLe)
    obtain ⟨⟨y,z⟩,hfLab⟩ := Sym2.mk_surjective (P.torsoOrdinaryEdge f).val
    have hy : F.drawing.point y ∈ Γ := hInside (F.drawing.ends _ hfLab.symm).left_mem
    have hz : F.drawing.point z ∈ Γ := hInside (F.drawing.ends _ hfLab.symm).right_mem
    let y' : U.verts := ⟨y,hy⟩
    let z' : U.verts := ⟨z,hz⟩
    have hAdj : U.Adj y z := ⟨P.torsoOrdinaryEdge f,hInside,hfLab.symm⟩
    let g : U.coe.edgeSet := ⟨s(y',z'),hAdj⟩
    have hG : U.hom.mapEdgeSet g = P.torsoOrdinaryEdge f := Subtype.ext hfLab
    have hNot : g.val ∉ B.society.edgeSet := by
      intro hg
      have hY : y' ∈ B.society.verts :=
        B.society.edge_vert (Subgraph.mem_edgeSet.mp hg)
      have hp : y' ∈ B.point ⁻¹' B.vortex := B.society_vertices.symm ▸ hY
      have hOn : B.point y' ∈ closure e.val := by
        rw [hPoint,← hArc]
        exact (F.drawing.ends _ hfLab.symm).left_mem
      exact Set.disjoint_left.mp hVortexAway (D.closure_subset_U e.property hOn) hp
    let g' : B.Edge := ⟨g,hNot⟩
    have hEnds : ({B.point (B.first g'),B.point (B.last g')} : Set s.Space) =
        {P.point (P.graph.left f).val,P.point (P.graph.right f).val} := by
      have hLab : s((B.first g').val,(B.last g').val) = (P.torsoOrdinaryEdge f).val :=
        (congrArg (Sym2.map Subtype.val) (B.label g')).symm.trans
          (congrArg (fun h : (S.torso ordinary).edgeSet => h.val) hG)
      have hLeft' : (P.graph.left f).val ∈ ⋃ i, S.boundary i :=
        mem_iUnion.mpr ⟨_,(P.ends f).1⟩
      have hRight' : (P.graph.right f).val ∈ ⋃ i, S.boundary i :=
        mem_iUnion.mpr ⟨_,(P.ends f).2⟩
      rw [hPoint,hPoint]
      rcases Sym2.eq_iff.mp hLab with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · rw [hl,hr,F.boundary_position _ hLeft',F.boundary_position _ hRight']
      · rw [hl,hr,F.boundary_position _ hRight',F.boundary_position _ hLeft',pair_comm]
    refine ⟨g',(hLine g').trans (hG.symm ▸ hArc),?_⟩
    rw [hEnds,hSub.closure_inter_V e.property,← hf']
    ext p
    constructor
    · rintro ⟨hp,hpV⟩
      obtain ⟨x,hx⟩ := P.drawing.vertex.surjective ⟨p,hpV⟩
      have hx' : (P.drawing.vertex x).val = p := congrArg Subtype.val hx
      have hIncident := (P.drawing.incident x f).mp (hx'.symm ▸ hp)
      rw [← hx',← P.point_drawn]
      exact hIncident.imp (congrArg (fun x : P.vertices => P.point x.val))
        (congrArg (fun x : P.vertices => P.point x.val))
    · rintro (rfl | rfl)
      · rw [P.point_drawn]
        exact ⟨(P.drawing.incident _ f).mpr (Or.inl rfl),(P.drawing.vertex _).property⟩
      · rw [P.point_drawn]
        exact ⟨(P.drawing.incident _ f).mpr (Or.inr rfl),(P.drawing.vertex _).property⟩
  choose edge hEdge hEnds using edgeAt
  exact B.exists_literalCycle_of_drawing_circuit D hCircuit hClosed (hDisk.symm ▸ hLe)
    hVortex hRim.symm vertex edge hVertex hEdge hEnds

/-- Nested linked zones give a literal starter nest. Rim vertices remain
disjoint because every smaller closed zone lies in the open next zone. -/
theorem TorsoCrossingDrawing.exists_literalNest_of_zones [ConnectedSpace s.Space]
    {Γ : Set s.Space} {B : TWVortexCollar s.Space (F.drawing.regionGraph Γ).verts
      (F.drawing.regionGraph Γ).coe}
    (hDisk : B.disk = Γ)
    (hPoint : ∀ x, B.point x = F.drawing.point x.val)
    (hLine : ∀ e, B.line e = F.drawing.line ((F.drawing.regionGraph Γ).hom.mapEdgeSet e.val))
    {J : Type} {major : Set V} (hSeven : IsSevenConnected G)
    (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order) (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    {n : ℕ} (Δ : Fin n → Set s.Space)
    (hClosed : ∀ i, IsClosedDisc (Δ i)) (hLe : ∀ i, Δ i ⊆ Γ)
    (hNest : ∀ i j, i < j → Δ i ⊆ discInt (Δ j))
    (hVortex : ∀ i, B.vortex ⊆ discInt (Δ i))
    (hRim : ∀ i, discBd (Δ i) ⊆ P.drawing.drawing.U)
    (hAway : ∀ i j, Disjoint (discBd (Δ i)) (inner j)) :
    ∃ N : B.LiteralNest n, ∀ i, (N.cycle i).disk = Δ i := by
  have hCycle (i : Fin n) : ∃ C : B.LiteralCycle, C.disk = Δ i ∧
      B.point '' twWalkVertices C.walk ⊆ discBd (Δ i) := by
    obtain ⟨D,hC,hSub,hD⟩ := GM11.exists_circuit_of_oArc (hClosed i).isOArc_discBd (hRim i)
    have hVortexAway : Disjoint D.U B.vortex := by
      rw [hD]
      exact Set.disjoint_left.mpr fun _ hd hv => (hVortex i hv).2 hd
    obtain ⟨C,hC',hV⟩ := F.exists_literalCycle_of_collar hDisk hPoint hLine hSeven hMajor hMajorA
      τ hOrder inner hFit D hSub hC (hClosed i) (hLe i) ((hVortex i).trans (discInt_subset _))
      hD (fun j => hD.symm ▸ hAway i j) hVortexAway
    exact ⟨C,hC',hV.symm ▸ hD ▸ D.V_subset_U⟩
  choose cycle hCycleDisk hCycleRim using hCycle
  refine ⟨⟨cycle,?_,?_⟩,hCycleDisk⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hyi := hCycleRim i (mem_image_of_mem B.point hi)
    have hyj := hCycleRim j (mem_image_of_mem B.point hj)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hNest i j h (discBd_subset _ hyi)).2 hyj
    · exact (hNest j i h (discBd_subset _ hyj)).2 hyi
  · intro i j hij
    change (cycle i).disk ⊂ (cycle j).disk
    rw [hCycleDisk,hCycleDisk]
    refine Set.ssubset_iff_subset_ne.mpr ⟨(hNest i j hij).trans (discInt_subset _),?_⟩
    intro h
    obtain ⟨e⟩ := (hClosed j).isOArc_discBd
    exact (hNest i j hij (h.symm ▸ discBd_subset _ (e 1).property)).2 (e 1).property

end Paper2.Surfaces.ApexSegregation.Placed
