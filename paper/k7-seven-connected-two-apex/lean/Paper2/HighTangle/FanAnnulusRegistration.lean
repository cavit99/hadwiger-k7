module

public import Paper2.HighTangle.AnnularOrder
public import Paper2.HighTangle.DrawnPaths
public import Paper2.HighTangle.FanRimQuotient

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor Surface GM09.PlanarNests

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}

/-- The two contacts and proper rail of one rerouted arm, all on the
original graph labels. -/
structure AnnularArm {a b c d : V} (P : G.Walk a b) (C : G.Walk c c) (D : G.Walk d d) where
  left : V
  right : V
  rail : G.Walk left right
  rail_path : rail.IsPath
  rail_subset : walkVertices rail ⊆ walkVertices P
  left_contact : walkVertices rail ∩ walkVertices C = {left}
  right_contact : walkVertices rail ∩ walkVertices D = {right}
  start : Bool → V
  finish : Bool → V
  contact : ∀ s, G.Walk (start s) (finish s)
  contact_path : ∀ s, (contact s).IsPath
  contact_vertices : ∀ s, walkVertices (contact s) =
    walkVertices P ∩ (if s then walkVertices D else walkVertices C)
  contact_edges : ∀ s e, e ∈ (contact s).edges →
    e ∈ P.edges ∧ e ∈ (if s then D.edges else C.edges)

/-- Register the proper annular rails and retain the full contact paths
for the subsequent rim contractions. -/
theorem labelled_annular_arms (d : SurfaceGraphDrawing S G) (hS : IsClosedSurface S)
    (hSphere : IsSphere S) {A B : Set S} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (hAB : A ⊆ interior B) {CN DN : Drawing S} (hCN : CN.IsSubdrawing d.drawing)
    (hDN : DN.IsSubdrawing d.drawing) (haC : discBd A = CN.U) (hbD : discBd B = DN.U)
    {c e : V} (C : G.Walk c c) (D : G.Walk e e)
    (hCV : CN.V = d.vertexPoint '' walkVertices C) (hDV : DN.V = d.vertexPoint '' walkVertices D)
    (hCE : CN.E = d.edgePoint '' {f | f ∈ C.edges}) (hDE : DN.E = d.edgePoint '' {f | f ∈ D.edges})
    {ι : Type} (a b : ι → V) (P : ∀ i, G.Walk (a i) (b i)) (PN : ι → Drawing S)
    (hPN : ∀ i, (PN i).IsSubdrawing d.drawing ∧ (PN i).IsPathBetween (d.vertexPoint (a i))
      (d.vertexPoint (b i)))
    (hPV : ∀ i, (PN i).V = d.vertexPoint '' walkVertices (P i))
    (hPE : ∀ i, (PN i).E = d.edgePoint '' {f | f ∈ (P i).edges})
    (hPD : Pairwise fun i j => Disjoint (PN i).V (PN j).V)
    (hleft : ∀ i, d.vertexPoint (a i) ∈ interior A) (hright : ∀ i, d.vertexPoint (b i) ∉ B)
    (touchC : ∀ i, IsDrawingPath (Drawing.inf d.drawing (PN i) CN))
    (touchD : ∀ i, IsDrawingPath (Drawing.inf d.drawing (PN i) DN)) :
    ∃ R : ∀ i, AnnularArm (P i) C D,
      (Pairwise fun k l : ι × Bool => Disjoint (walkVertices ((R k.1).contact k.2))
        (walkVertices ((R l.1).contact l.2))) ∧
      (∀ i, d.vertexPoint '' walkInterior (R i).rail ⊆ interior B \ A) ∧
      ∀ i k j l,
        PairsCrossOn CN.U (d.vertexPoint (R i).left) (d.vertexPoint (R k).left)
          (d.vertexPoint (R j).left) (d.vertexPoint (R l).left) ↔
        PairsCrossOn DN.U (d.vertexPoint (R i).right) (d.vertexPoint (R k).right)
          (d.vertexPoint (R j).right) (d.vertexPoint (R l).right) := by
  classical
  obtain ⟨Q, x, y, hQ, _, hreg⟩ := registered_annular_rungs hS hSphere hCN hDN hA hB
    haC hbD hAB PN _ _ hPN hPD hleft hright
  let l (i) := d.vertex.symm ⟨x i, hCN.1 (hQ i).2.2.1⟩
  let r (i) := d.vertex.symm ⟨y i, hDN.1 (hQ i).2.2.2.1⟩
  have hl (i) : d.vertexPoint (l i) = x i := congrArg Subtype.val (d.vertex.apply_symm_apply _)
  have hr (i) : d.vertexPoint (r i) = y i := congrArg Subtype.val (d.vertex.apply_symm_apply _)
  have lir (i) : ∃ W : G.Walk (l i) (r i), W.IsPath ∧ (Q i).V = d.vertexPoint '' walkVertices W := by
    apply d.path_of_subdrawing ((hQ i).1.trans (hPN i).1)
    rw [hl, hr]
    exact (hQ i).2.1
  choose W hW hWV using lir
  choose lc ec KC hKC hKCV hKCE using fun i =>
    d.common_path_of_drawn_intersection (hPN i).1 hCN (P i) C (hPV i) (hPE i) hCV hCE (touchC i)
  choose rc fc KD hKD hKDV hKDE using fun i =>
    d.common_path_of_drawn_intersection (hPN i).1 hDN (P i) D (hPV i) (hPE i) hDV hDE (touchD i)
  have hwP (i) : walkVertices (W i) ⊆ walkVertices (P i) := by
    intro v hv
    have h := (hQ i).1.1 ((hWV i).symm ▸ mem_image_of_mem d.vertexPoint hv)
    rw [hPV, d.vertexPoint_injective.mem_set_image] at h
    exact h
  have onRim (i) (s : Bool) : walkVertices (W i) ∩ (if s then walkVertices D else walkVertices C) =
      {if s then r i else l i} := by
    ext v
    constructor
    · rintro ⟨hv, ht⟩
      have hvQ := (Q i).V_subset_U ((hWV i).symm ▸ mem_image_of_mem d.vertexPoint hv)
      cases s
      · have h : d.vertexPoint v ∈ (Q i).U ∩ CN.U :=
          ⟨hvQ, CN.V_subset_U (hCV.symm ▸ mem_image_of_mem d.vertexPoint ht)⟩
        rw [(hQ i).2.2.2.2.1] at h
        exact d.vertexPoint_injective ((mem_singleton_iff.1 h).trans (hl i).symm)
      · have h : d.vertexPoint v ∈ (Q i).U ∩ DN.U :=
          ⟨hvQ, DN.V_subset_U (hDV.symm ▸ mem_image_of_mem d.vertexPoint ht)⟩
        rw [(hQ i).2.2.2.2.2.1] at h
        exact d.vertexPoint_injective ((mem_singleton_iff.1 h).trans (hr i).symm)
    · cases s
      · rintro (rfl : v = l i)
        refine ⟨(W i).start_mem_support, ?_⟩
        have h := (hQ i).2.2.1
        rwa [← hl i, hCV, d.vertexPoint_injective.mem_set_image] at h
      · rintro (rfl : v = r i)
        refine ⟨(W i).end_mem_support, ?_⟩
        have h := (hQ i).2.2.2.1
        rwa [← hr i, hDV, d.vertexPoint_injective.mem_set_image] at h
  let R (i) : AnnularArm (P i) C D :=
    { left := l i, right := r i, rail := W i, rail_path := hW i, rail_subset := hwP i
      left_contact := onRim i false, right_contact := onRim i true
      start := fun s => if s then rc i else lc i
      finish := fun s => if s then fc i else ec i
      contact := fun s => Bool.rec (motive := fun s =>
        G.Walk (if s then rc i else lc i) (if s then fc i else ec i)) (KC i) (KD i) s
      contact_path := fun s => Bool.rec (hKC i) (hKD i) s
      contact_vertices := fun s => Bool.rec (hKCV i) (hKDV i) s
      contact_edges := fun s => Bool.rec (hKCE i) (hKDE i) s }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro k j hk
    refine Set.disjoint_left.2 fun z hz hj => ?_
    have hk1 := (R k.1).contact_vertices k.2
    have hj1 := (R j.1).contact_vertices j.2
    rw [hk1] at hz
    rw [hj1] at hj
    by_cases he : k.1 = j.1
    · have hs : k.2 ≠ j.2 := fun h => hk (Prod.ext he h)
      have off : Disjoint (walkVertices C) (walkVertices D) := by
        refine Set.disjoint_left.2 fun z hc hd => ?_
        have hca : d.vertexPoint z ∈ discBd A := haC.symm ▸ CN.V_subset_U (hCV.symm ▸ mem_image_of_mem _ hc)
        have hdb : d.vertexPoint z ∈ discBd B := hbD.symm ▸ DN.V_subset_U (hDV.symm ▸ mem_image_of_mem _ hd)
        exact ((GM14.IsClosedDisc.frontier_eq_discBd hS hB).symm ▸ hdb :
          d.vertexPoint z ∈ frontier B).2 (hAB (discBd_subset A hca))
      rcases k with ⟨i, s⟩
      rcases j with ⟨j, t⟩
      cases s <;> cases t
      · exact hs rfl
      · exact Set.disjoint_left.1 off hz.2 hj.2
      · exact Set.disjoint_left.1 off hj.2 hz.2
      · exact hs rfl
    · have hzP : d.vertexPoint z ∈ (PN k.1).V := (hPV k.1).symm ▸ mem_image_of_mem _ hz.1
      have hjP : d.vertexPoint z ∈ (PN j.1).V := (hPV j.1).symm ▸ mem_image_of_mem _ hj.1
      exact Set.disjoint_left.1 (hPD he) hzP hjP
  · rintro i _ ⟨v, ⟨hv, hvn⟩, rfl⟩
    refine (hQ i).2.2.2.2.2.2 ⟨(Q i).V_subset_U ((hWV i).symm ▸ mem_image_of_mem _ hv), ?_⟩
    rintro (he | he)
    · exact hvn (Or.inl (d.vertexPoint_injective (he.trans (hl i).symm)))
    · exact hvn (Or.inr (d.vertexPoint_injective (he.trans (hr i).symm)))
  · intro i k j l
    simpa only [R, hl, hr] using hreg i k j l

/-- The projected interior of a proper rail is unchanged by contracting
contact paths. It stays disjoint from both quotient rims. -/
theorem AnnularArm.project_rail {a b c e : V} {P : G.Walk a b} {C : G.Walk c c} {D : G.Walk e e}
    (R : AnnularArm P C D) {W : Type} (p : V → W) (hne : p R.left ≠ p R.right)
    (fixed : ∀ v ∉ walkVertices C ∪ walkVertices D, p ⁻¹' {p v} = {v}) :
    ∃ K : (quotientGraph G p).Walk (p R.left) (p R.right), K.IsPath ∧
      walkVertices K = p '' walkVertices R.rail ∧
      Disjoint (walkInterior K) (p '' (walkVertices C ∪ walkVertices D)) := by
  have hAway : Disjoint (walkInterior R.rail) (walkVertices C ∪ walkVertices D) := by
    refine Set.disjoint_left.2 ?_
    rintro v ⟨hv, hne⟩ (hc | hd)
    · have hl : v ∈ walkVertices R.rail ∩ walkVertices C := ⟨hv, hc⟩
      rw [R.left_contact] at hl
      exact hne (Or.inl hl)
    · have hr : v ∈ walkVertices R.rail ∩ walkVertices D := ⟨hv, hd⟩
      rw [R.right_contact] at hr
      exact hne (Or.inr hr)
  have hFixed (v : V) (hv : v ∈ walkInterior R.rail) : p ⁻¹' {p v} = {v} :=
    fixed v (fun h => Set.disjoint_left.1 hAway hv h)
  obtain ⟨K, hK, hV, hI⟩ := project_path_with_singleton_interiors p R.rail R.rail_path hne hFixed
  refine ⟨K, hK, hV, ?_⟩
  rw [hI]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  have hw' : w ∈ p ⁻¹' {p v} := h
  rw [hFixed v hv] at hw'
  exact Set.disjoint_left.1 hAway hv ((mem_singleton_iff.1 hw') ▸ hw)

end Paper2.HighTangle
