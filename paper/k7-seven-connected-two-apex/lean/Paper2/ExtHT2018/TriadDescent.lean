module

public import Paper2.ExtHT2018.Tripod
public import Paper2.ExtHT2018.SplitTriad

/-! Descending a triad through successive conforming splits. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

theorem diskLinks_of_conforming_expansion {A B : GraphWithDisks} [Finite A.Vertex]
    (h : Relation.ReflTransGen ConformingStep A B)
    (hA : ∀ v, (diskLink A.disks v).Connected) :
    ∀ v, (diskLink B.disks v).Connected := by
  have hall : Finite B.Vertex ∧ ∀ v, (diskLink B.disks v).Connected := by
    induction h with
    | refl => exact ⟨inferInstance,hA⟩
    | tail _ hs ih =>
      obtain ⟨v,S,_,rfl⟩ := hs
      have := ih.1
      exact ⟨inferInstance,S.connected_diskLinks_of_split ih.2⟩
  exact hall.2

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

private abbrev base : GraphWithDisks :=
  ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩

private theorem triple_eq {U : Type} [Finite U] {K : Set U} (hK : K.ncard = 3)
    {x y z : U} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : ({x,y,z} : Set U) = K := by
  have hc : ({x,y,z} : Set U).ncard = 3 := Set.ncard_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
  exact Set.eq_of_subset_of_ncard_le
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) (by rw [hc,hK])

/-- A triad minor on a conforming expansion gives a weak T-edge
minor or a second vertex with the same three neighbours as a cubic
vertex, in a possibly smaller conforming expansion. -/
theorem fixed_mesh_triad_descent {V : Type} {G : SimpleGraph V} {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {K : Set A.Vertex} (hK : K.ncard = 3) (hpair : K.Pairwise (Confluent A.disks))
    (hno : ∀ C ∈ A.disks, ¬ K ⊆ C.verts) (hminor : IsMinor (addTripod A.graph K) G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ B ∧
      ((∃ a b u, B.graph.Adj a b ∧ u ≠ a ∧ u ≠ b ∧
        (∀ C ∈ B.disks, C.Adj a b → u ∉ C.verts) ∧
        IsMinor (addEdge (subdivideEdge B.graph a b) none (some u)) G) ∨
      ∃ v : B.Vertex, (B.graph.neighborSet v).ncard = 3 ∧
        IsMinor (addTripod B.graph (B.graph.neighborSet v)) G) := by
  classical
  induction hexp with
  | refl =>
    have hclique : (kleinMesh 4).IsClique K := by
      intro x hx y hy hne
      obtain ⟨C,hC,hxC,hyC⟩ := hpair hx hy hne
      exact hC.2.2 hxC hyC hne
    obtain ⟨C,hC,hsub,_⟩ := clique_in_triangular_disk le_rfl K hclique
    exact (hno C hC hsub).elim
  | @tail A B hAB hstep ih =>
    obtain ⟨v,S,hconf,rfl⟩ := hstep
    let P := ExpansionProjection.ofSplit S
    have hc := (triangular_disks (j := 4) le_rfl).1
    have hf := (triangular_disks (j := 4) le_rfl).2.1
    obtain ⟨hfin,hcA⟩ := circuits_of_conforming_expansion hAB hc
    have hnext : Relation.ReflTransGen ConformingStep base
        ⟨Option A.Vertex,S.graph,S.disks A.disks⟩ :=
      .tail hAB ⟨v,S,hconf,rfl⟩
    by_cases hi : Set.InjOn P.project K
    · have hcard := hi.ncard_image.trans hK
      have hpair' : (P.project '' K).Pairwise (Confluent A.disks) := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
        obtain ⟨_,⟨C,hC,rfl⟩,hx',hy'⟩ := hpair hx hy (fun h => hn (congrArg P.project h))
        exact ⟨C,hC,S.lift_project_mem C hx',S.lift_project_mem C hy'⟩
      by_cases hd : ∃ C ∈ A.disks, P.project '' K ⊆ C.verts
      · obtain ⟨C,hC,hsub⟩ := hd
        obtain ⟨u,hu,huC⟩ := Set.not_subset.mp (hno _ ⟨C,hC,rfl⟩)
        have proj_mem {z : Option A.Vertex} (hz : z ∈ K) : z.getD v ∈ C.verts :=
          hsub ⟨z,hz,rfl⟩
        have huv : u.getD v = v := by
          by_contra hn
          exact huC (S.mem_lift_of_projected_mem_of_ne (hcA C hC) (proj_mem hu) hn)
        obtain ⟨mate,hm,hmu⟩ := S.exists_lift_vertex_of_projected_mem (hcA C hC) (proj_mem hu)
        have hne : u ≠ mate := fun he => huC (he.symm ▸ hm)
        have htwo : (K \ {u}).ncard = 2 := by
          have h := Set.ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hu)
          rw [Set.ncard_singleton,hK] at h
          omega
        obtain ⟨x,y,hxy,hrest⟩ := Set.ncard_eq_two.mp htwo
        have hx : x ∈ K \ {u} := hrest.symm ▸ (Or.inl rfl : x ∈ ({x,y} : Set _))
        have hy : y ∈ K \ {u} := hrest.symm ▸ (Or.inr rfl : y ∈ ({x,y} : Set _))
        have hux : u.getD v ≠ x.getD v := fun h => hx.2 (hi hu hx.1 h).symm
        have huy : u.getD v ≠ y.getD v := fun h => hy.2 (hi hu hy.1 h).symm
        have hxc : x ∈ (S.lift C).verts :=
          S.mem_lift_of_projected_mem_of_ne (hcA C hC) (proj_mem hx.1) (fun h => hux (huv.trans h.symm))
        have hyc : y ∈ (S.lift C).verts :=
          S.mem_lift_of_projected_mem_of_ne (hcA C hC) (proj_mem hy.1) (fun h => huy (huv.trans h.symm))
        have htriple := triple_eq hK hu hx.1 hy.1 (Ne.symm hx.2) (Ne.symm hy.2) hxy
        have hno' (E : S.graph.Subgraph) (hE : E ∈ S.disks A.disks)
            (huE : u ∈ E.verts) (hxE : x ∈ E.verts) (hyE : y ∈ E.verts) : False :=
          hno E hE (htriple ▸ insert_subset huE (insert_subset hxE (singleton_subset_iff.mpr hyE)))
        have hcover := (circuit_double_cover_of_expansion hnext hc hf).2
        have hlinks := diskLinks_of_conforming_expansion hnext fixed_mesh_connected_diskLinks
        have hNbr := S.degree_three_mate_of_nonconfluent_triple hcA
          (diskIntersections_of_expansion hAB triangular_diskIntersections) hcover hlinks
          hmu.symm hne hux huy hxy (hpair hu hx.1 (Ne.symm hx.2)) (hpair hu hy.1 (Ne.symm hy.2))
          hno' hC hm hxc hyc
        have hEq : S.graph.neighborSet mate = K := hNbr.trans htriple
        exact ⟨_,hnext,Or.inr ⟨mate,hEq.symm ▸ hK,hEq.symm ▸ hminor⟩⟩
      · exact ih hcard hpair' (fun C hC h => hd ⟨C,hC,h⟩) ((P.addTripod_isMinor K).trans hminor)
    · have duplicate : ∃ x ∈ K, ∃ y ∈ K, P.project x = P.project y ∧ x ≠ y := by
        by_contra! hn
        exact hi fun x hx y hy h => hn x hx y hy h
      obtain ⟨a,ha,b,hb,he,hab⟩ := duplicate
      have hn : ¬ K ⊆ ({a,b} : Set (Option A.Vertex)) := by
        intro h
        have hh := Set.ncard_le_ncard h
        rw [hK,Set.ncard_pair hab] at hh
        omega
      obtain ⟨u,hu,hun⟩ := Set.not_subset.mp hn
      have hua : u ≠ a := fun h => hun (Or.inl h)
      have hub : u ≠ b := fun h => hun (Or.inr h)
      have hab' : S.graph.Adj a b := by
        rcases Split.split_mates_of_project_eq he hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact S.first_mate_adj.symm
        · exact S.first_mate_adj
      have ht := triple_eq hK ha hb hu hab hua.symm hub.symm
      have hno' (C : S.graph.Subgraph) (hC : C ∈ S.disks A.disks)
          (h : C.Adj a b) (huC : u ∈ C.verts) : False :=
        hno C hC (ht ▸ insert_subset h.fst_mem (insert_subset h.snd_mem (singleton_subset_iff.mpr huC)))
      exact ⟨_,hnext,Or.inl ⟨a,b,u,hab',hua,hub,hno',
        (tEdge_minor_addTripod (F := S.graph) a b u).trans (ht.symm ▸ hminor)⟩⟩

end Paper2.Surfaces.KleinSquareMesh
