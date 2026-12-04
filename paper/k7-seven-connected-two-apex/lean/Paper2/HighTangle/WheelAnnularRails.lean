module

public import Paper2.HighTangle.WheelCleanAnnulus

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface

attribute [local instance] wheelCopyOrder

variable {p : ℕ} {U : Type} {Q : SimpleGraph U}

theorem TemplateSubdivision.replacement_in_liftWalk {W : Type} [LinearOrder W] {H : SimpleGraph W}
    (S : TemplateSubdivision H Q) {a b u v : W} (P : H.Walk a b) (e : H.Adj u v)
    (he : s(u, v) ∈ P.edges) : walkVertices (S.replacement e) ⊆ walkVertices (S.liftWalk P) := by
  intro x hx
  induction P with
  | nil => exact (List.not_mem_nil he).elim
  | @cons a c b k P ih =>
    change x ∈ ((S.replacement k).append (S.liftWalk P)).support
    rw [Walk.mem_support_append_iff]
    rcases List.mem_cons.1 he with hh | hh
    · left
      have hi := (templateEdgeIndex_pair e).trans (hh.trans (templateEdgeIndex_pair k).symm)
      have h' : templateEdgeIndex e = templateEdgeIndex k := by
        apply Subtype.ext
        rcases Sym2.mk_eq_mk_iff.1 hi with h | h
        · exact h
        · exact ((templateEdgeIndex e).2.1.asymm (show (templateEdgeIndex e).val.2 <
            (templateEdgeIndex e).val.1 by
              rw [congrArg Prod.fst h, congrArg Prod.snd h]
              exact (templateEdgeIndex k).2.1)).elim
      exact (S.mem_replacement k).2 (h' ▸ (S.mem_replacement e).1 hx)
    · exact Or.inr (ih hh)

private theorem copy_walk_support {i : Fin p} {a b : Fin 93} (P : wheelGadget.Walk a b)
    {v : Fin p × Fin 93} :
    v ∈ walkVertices (P.map (wheelCopyEmbedding i).toHom) ↔ v.1 = i ∧ v.2 ∈ P.support := by
  change v ∈ (P.map (wheelCopyEmbedding i).toHom).support ↔ _
  rw [Walk.support_map, List.mem_map]
  exact ⟨fun ⟨w, hw, he⟩ => ⟨(congrArg Prod.fst he).symm, congrArg Prod.snd he ▸ hw⟩,
    fun h => ⟨v.2, h.2, Prod.ext h.1.symm rfl⟩⟩

private theorem lift_disjoint_of_disjoint (S : TemplateSubdivision (wheelCopies p) Q)
    {a b c d : Fin p × Fin 93} (P : (wheelCopies p).Walk a b) (W : (wheelCopies p).Walk c d)
    (h : Disjoint (walkVertices P) (walkVertices W)) :
    Disjoint (walkVertices (S.liftWalk P)) (walkVertices (S.liftWalk W)) := by
  have he := walk_edges_disjoint_of_one_vertex P W (x := a) fun _ hx =>
    (Set.disjoint_left.1 h hx.1 hx.2).elim
  rw [Set.disjoint_iff_inter_eq_empty, S.inter_liftWalks P W he, Set.disjoint_iff_inter_eq_empty.1 h,
    image_empty]

variable (S : TemplateSubdivision (wheelCopies p) Q) (D : SurfaceGraphDrawing SphereSpace Q)
  (i : Fin p) (E : WheelEnclosure S D i 0)

/-- Every subdivided radial rail stays on the inner ring or on its exterior
side. The four rails also retain disjoint supports. -/
theorem wheel_lifted_rails :
    (∀ k : Fin 4, ∀ u ∈ (S.liftWalk ((wheelRail k).map (wheelCopyEmbedding i).toHom)).support,
      D.vertexPoint u ∉ interior E.disc) ∧
    Pairwise (fun j k : Fin 4 => Disjoint
      (walkVertices (S.liftWalk ((wheelRail j).map (wheelCopyEmbedding i).toHom)))
      (walkVertices (S.liftWalk ((wheelRail k).map (wheelCopyEmbedding i).toHom)))) := by
  let f := (wheelCopyEmbedding i).toHom
  let C := wheelCopyRing i 0
  constructor
  · intro k u hu
    let T := (wheelRailTail k).map f
    let e := f.map_adj (wheelGadget_port_adj 1 k)
    have hOuter : D.vertexPoint (S.vertex (i, wheelRingIn 6 k)) ∉ E.disc := by
      let N : (wheelCopies p).Walk (i, wheelRingIn 6 k) (i, wheelRingIn 6 k) := .nil
      have hN : walkVertices N ⊆ wheelOutside i (wheelMiddle 0) := by
        intro w hw
        have h : w = (i, wheelRingIn 6 k) := List.mem_singleton.1 hw
        subst w
        exact Or.inr (by change 1 < wheelLayer (wheelRingIn 6 k); rw [wheelRingIn, wheelRing_layer]; decide)
      exact fun h => Set.disjoint_left.1 E.exterior_disjoint h
        (E.outside N hN (S.drawnWalk_mem_of_mem_support D N N.start_mem_support))
    have hT : walkVertices T ∩ walkVertices C ⊆ {(i, wheelRingOut 1 k)} := by
      intro w hw
      have hT' := copy_walk_support (wheelRailTail k) |>.1 hw.1
      have hC' : w.2 ∈ (wheelGadgetRing 1).support :=
        (copy_walk_support (wheelGadgetRing 1)).1 hw.2 |>.2
      exact Prod.ext hT'.1 (wheelRailTail_ring_inter k ⟨hT'.2, hC'⟩)
    have hMeet : walkVertices (S.liftWalk T).reverse ∩ walkVertices (S.liftWalk C) ⊆
        {S.vertex (i, wheelRingOut 1 k)} := by
      intro w hw
      have h := hw.1
      change w ∈ (S.liftWalk T).reverse.support at h
      rw [Walk.support_reverse, List.mem_reverse] at h
      have hh : w ∈ walkVertices (S.liftWalk T) ∩ walkVertices (S.liftWalk C) := ⟨h, hw.2⟩
      rw [S.inter_liftWalks T C (walk_edges_disjoint_of_one_vertex T C hT)] at hh
      obtain ⟨v, hv, rfl⟩ := hh
      exact congrArg S.vertex (hT hv)
    have hPath : (S.liftWalk T).reverse.IsPath :=
      (S.liftWalk_isPath ((wheelRailTail_isPath k).map (wheelCopyEmbedding i).injective)).reverse
    have Hring {v : U} (h : v ∈ (S.liftWalk C).support) : D.vertexPoint v ∉ interior E.disc := by
      have hB := D.vertex_mem_walkTrace (S.liftWalk C) h
      change D.vertexPoint v ∈ (S.drawnWalk D (wheelCopyRing i 0)).U at hB
      rw [← E.frontier_eq] at hB
      exact fun hi => hB.2 hi
    change u ∈ ((S.replacement e).append (S.liftWalk T)).support at hu
    rcases (Walk.mem_support_append_iff _ _).1 hu with hs | ht
    · apply Hring (S.replacement_in_liftWalk C e ?_ hs)
      change s(f (wheelRingIn 1 k), f (wheelRingOut 1 k)) ∈ ((wheelGadgetRing 1).map f).edges
      rw [Walk.edges_map]
      exact List.mem_map.2 ⟨_, wheelRail_first_edge k, rfl⟩
    · by_cases hEnd : u = S.vertex (i, wheelRingOut 1 k)
      · rw [hEnd]
        apply Hring ((S.branch_mem_liftWalk C).2 ?_)
        change (i, wheelRingOut 1 k) ∈ walkVertices (wheelCopyRing i 0)
        rw [wheelCopyRing_vertices]
        refine ⟨rfl, ?_⟩
        change wheelLayer (wheelRingOut 1 k) = 1
        rw [wheelRingOut, wheelRing_layer]
        rfl
      · have h' : u ∈ (S.liftWalk T).reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
        exact fun hu => (D.walk_same_side_before_last _ hPath _ E.isClosedDisc.isClosed E.frontier_eq
          hMeet u h' hEnd).2 hOuter (interior_subset hu)
  · intro j k hne
    apply lift_disjoint_of_disjoint
    exact Set.disjoint_left.2 fun _ hj hk =>
      Set.disjoint_left.1 (wheelRails_disjoint hne) (copy_walk_support _ |>.1 hj).2
        (copy_walk_support _ |>.1 hk).2

end Paper2.HighTangle
