module

public import Paper2.ExtHT2018.CubicTwin
public import Paper2.ExtHT2018.TriadDescent

/-! Descend weak T-edges until the third vertex and the edge acquire a
common face. The split that separates them gives two cubic twins. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {D : Disks F}

theorem Confluent.symm {a b : U} : Confluent D a b → Confluent D b a := by
  rintro ⟨C,hC,ha,hb⟩
  exact ⟨C,hC,hb,ha⟩

private theorem disk_adj_of_adj
    (hi : DiskIntersections D)
    (hd : ∀ e ∈ F.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    {C : F.Subgraph} (hC : C ∈ D)
    {a b : U} (hab : F.Adj a b) (ha : a ∈ C.verts) (hb : b ∈ C.verts) :
    C.Adj a b := by
  obtain ⟨E,J,hEJ,hpair⟩ := Set.ncard_eq_two.mp (hd s(a,b) hab)
  have other {Q : F.Subgraph} (hn : C ≠ Q) (hm : Q ∈ ({E,J} : Set F.Subgraph)) :
      C.Adj a b := by
    have hQ : Q ∈ {C ∈ D | s(a,b) ∈ C.edgeSet} := hpair.symm ▸ hm
    have he : Q.Adj a b := hQ.2
    exact (hi hC hQ.1 hn hab.ne ⟨ha,he.fst_mem⟩ ⟨hb,he.snd_mem⟩).1
  by_cases he : C = E
  · exact other (he.symm ▸ hEJ) (Or.inr rfl)
  · exact other he (Or.inl rfl)

private theorem nonconforming_of_separated_edge_pair [Finite U]
    (hc : ∀ C ∈ D, IsCircuit C)
    (hd : ∀ e ∈ F.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    {a b u : U} (hab : F.Adj a b) (hno : ∀ C ∈ D, C.Adj a b → u ∉ C.verts)
    (S : Split F a) (hS : S.first = F.neighborSet a \ {b,u}) :
    ¬ S.Conforming D := by
  intro hconf
  obtain ⟨C,E,hCE,hpair⟩ := Set.ncard_eq_two.mp (hd s(a,b) hab)
  have hC : C ∈ {C ∈ D | s(a,b) ∈ C.edgeSet} := hpair.symm ▸ Or.inl rfl
  have hE : E ∈ {C ∈ D | s(a,b) ∈ C.edgeSet} := hpair.symm ▸ Or.inr rfl
  have cross {P : F.Subgraph} (hP : P ∈ D) (hp : P.Adj a b) : S.Crosses P := by
    obtain ⟨x,y,hxy,hNbr⟩ := exists_two_disk_neighbours (hc P hP) a hp.fst_mem
    have other : ∃ z ≠ b, P.Adj a z := by
      rcases (hNbr b).mp hp with rfl | rfl
      · exact ⟨y,hxy.symm,(hNbr y).mpr (Or.inr rfl)⟩
      · exact ⟨x,hxy,(hNbr x).mpr (Or.inl rfl)⟩
    obtain ⟨z,hzb,hz⟩ := other
    have hzu : z ≠ u := fun he => hno P hP hp (he ▸ hz.snd_mem)
    exact ⟨z,hS.symm ▸ ⟨P.adj_sub hz,by simp [hzb,hzu]⟩,b,
      fun hb => (hS ▸ hb).2 (Or.inl rfl),hz,hp⟩
  have hI := hconf.crossing_intersection hC.1 hE.1 (cross hC.1 hC.2) (cross hE.1 hE.2) hCE
  have hCb : C.Adj a b := hC.2
  have hEb : E.Adj a b := hE.2
  exact hab.ne.symm (show b ∈ ({a} : Set U) from hI ▸ ⟨hCb.snd_mem,hEb.snd_mem⟩)

private theorem Split.confluent_edge_of_split_mates
    (hi : DiskIntersections D)
    {v : U} (S : Split F v) {a b u : Option U}
    (hab : a ≠ b) (he : a.getD v = b.getD v) (hua : u ≠ a) (hub : u ≠ b)
    (hau : Confluent (S.disks D) a u) (hbu : Confluent (S.disks D) b u) :
    ∃ C ∈ S.disks D, C.Adj a b ∧ u ∈ C.verts := by
  obtain ⟨_,⟨C,hC,rfl⟩,ha,huC⟩ := hau
  obtain ⟨_,⟨E,hE,rfl⟩,hb,huE⟩ := hbu
  have hadj {P : F.Subgraph} (ha : a ∈ (S.lift P).verts) (hb : b ∈ (S.lift P).verts) :
      (S.lift P).Adj a b := by
    rcases Split.split_mates_of_project_eq he hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ((S.lift_first_mate P).mpr (S.crosses_of_both_lift_vertices P ha hb)).symm
    · exact (S.lift_first_mate P).mpr (S.crosses_of_both_lift_vertices P hb ha)
  by_cases hbC : b ∈ (S.lift C).verts
  · exact ⟨_,⟨C,hC,rfl⟩,hadj ha hbC,huC⟩
  by_cases haE : a ∈ (S.lift E).verts
  · exact ⟨_,⟨E,hE,rfl⟩,hadj haE hb,huE⟩
  have hne : a.getD v ≠ u.getD v := by
    intro h
    rcases Split.split_mates_of_project_eq he hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases Split.split_mates_of_project_eq h hua.symm with ⟨_,rfl⟩ | ⟨h',_⟩
      · exact hub rfl
      · exact Option.some_ne_none _ h'.symm
    · rcases Split.split_mates_of_project_eq h hua.symm with ⟨h',_⟩ | ⟨_,rfl⟩
      · exact Option.some_ne_none _ h'
      · exact hub rfl
  have hCE : C ≠ E := fun h => haE (h ▸ ha)
  obtain ⟨hca,hea,_⟩ := hi hC hE hCE hne
    ⟨S.lift_project_mem C ha,he.symm ▸ S.lift_project_mem E hb⟩
    ⟨S.lift_project_mem C huC,S.lift_project_mem E huE⟩
  let p := S.endpoint (a.getD v) (u.getD v)
  have hp : p.getD v = a.getD v := ExpansionProjection.projected_endpoint S _ _
  have hpC := (S.lift_adj_of_adj C hca).fst_mem
  have hpE := (S.lift_adj_of_adj E hea).fst_mem
  by_cases hpa : p = a
  · exact (haE (hpa ▸ hpE)).elim
  · have hpb : p = b := by
      rcases Split.split_mates_of_project_eq he hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases Split.split_mates_of_project_eq hp hpa with ⟨_,h⟩ | ⟨h,_⟩
        · exact (Option.some_ne_none _ h.symm).elim
        · exact h
      · rcases Split.split_mates_of_project_eq hp hpa with ⟨h,_⟩ | ⟨_,h⟩
        · exact h
        · exact (Option.some_ne_none _ h).elim
    exact (hbC (hpb ▸ hpC)).elim

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

private abbrev base : GraphWithDisks :=
  ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩

/-- A weak T-edge descends to a cubic twin minor. Unless the three feet
are the neighbours of a cubic vertex in the current expansion, the
expansion supporting the twin has strictly smaller order. -/
theorem fixed_mesh_tEdge_descent_with_order {V : Type} {G : SimpleGraph V} {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A)
    (hfree : ¬ HasK7Minor G)
    {a b u : A.Vertex} (hab : A.graph.Adj a b) (hua : u ≠ a) (hub : u ≠ b)
    (hno : ∀ C ∈ A.disks, C.Adj a b → u ∉ C.verts)
    (hminor : IsMinor (addEdge (subdivideEdge A.graph a b) none (some u)) G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B ∧
      Nat.card B.Vertex ≤ Nat.card A.Vertex ∧
      (Nat.card B.Vertex = Nat.card A.Vertex → ∃ w : A.Vertex, A.graph.neighborSet w = {a,b,u}) ∧
      ∃ v : B.Vertex, (B.graph.neighborSet v).ncard = 3 ∧ IsMinor (cubicTwin B.graph v) G := by
  classical
  induction hexp with
  | refl =>
    obtain ⟨⟨C,hC,ha,hu⟩,⟨E,hE,hb,hue⟩⟩ :=
      fixed_mesh_tEdge_confluent (A := base) .refl hfree hua hub hminor
    have hau := hC.2.2 ha hu hua.symm
    have hbu := hE.2.2 hb hue hub.symm
    have hclique : (kleinMesh 4).IsClique ({a,b,u} : Set (Vertex 4)) := by
      rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hn
      all_goals first
        | exact (hn rfl).elim
        | exact hab | exact hab.symm | exact hau | exact hau.symm | exact hbu | exact hbu.symm
    obtain ⟨Q,hQ,hsub,_⟩ := clique_in_triangular_disk le_rfl _ hclique
    have hQab : Q.Adj a b := by
      rw [hQ.1]
      exact ⟨hsub (Or.inl rfl),hsub (Or.inr (Or.inl rfl)),hab⟩
    exact (hno Q hQ hQab (hsub (Or.inr (Or.inr rfl)))).elim
  | @tail A B hexp hstep ih =>
    obtain ⟨v,S,hS,rfl⟩ := hstep
    have hwhole := Relation.ReflTransGen.tail hexp
      (show ConformingStep A ⟨Option A.Vertex,S.graph,S.disks A.disks⟩ from ⟨v,S,hS,rfl⟩)
    obtain ⟨hfinite,hc⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
    obtain ⟨hnew,hcover⟩ := circuit_double_cover_of_expansion hwhole
      (triangular_disks (j := 4) le_rfl).1 (triangular_disks (j := 4) le_rfl).2.1
    have hi := diskIntersections_of_expansion hexp triangular_diskIntersections
    have hinew := S.diskIntersections_of_conforming hi hS
    have hno' (C : S.graph.Subgraph) (hC : C ∈ S.disks A.disks)
        (hu : u ∈ C.verts) (ha : a ∈ C.verts) : b ∉ C.verts :=
      fun hb => hno C hC (disk_adj_of_adj hinew hcover hC hab ha hb) hu
    obtain ⟨hau,hbu⟩ := fixed_mesh_tEdge_confluent hwhole hfree hua hub hminor
    have hend {a b : Option A.Vertex} (hab : S.graph.Adj a b)
        (hu : u ≠ b) (hno : ∀ C ∈ S.disks A.disks, C.Adj a b → u ∉ C.verts)
        (hm : IsMinor (addEdge (subdivideEdge S.graph a b) none (some u)) G) :
        ¬ S.graph.Adj a u := by
      intro hau
      by_cases hd : 4 ≤ (S.graph.neighborSet a).ncard
      · obtain ⟨T,hT,hmT⟩ := split_minor_of_tEdge_at_large_endpoint hab hau hu.symm hd
        have hbad := nonconforming_of_separated_edge_pair hnew hcover hab hno T hT
        obtain ⟨w,R,hR,hmR⟩ := nonconformingSplitMinor_descends hwhole fixed_mesh_connected_diskLinks
          ⟨a,T,hbad,hmT.trans hm⟩
        exact hfree ((fixed_mesh_enlargement_hasK7Minor (.split w R hR)).trans hmR)
      · have hmin : MinDegree (kleinMesh 4) 3 := fun p =>
          Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) p)
        have h₃ := (finite_minDegree_of_expansion hwhole hmin).2 a
        have hdeg : (S.graph.neighborSet a).ncard = 3 := by
          change 3 ≤ (S.graph.neighborSet a).ncard at h₃
          omega
        obtain ⟨C,hC,hCa,hCu⟩ := exists_disk_of_degree_three hnew hinew hcover hab hau hu.symm hdeg
        exact hno C hC hCa hCu.snd_mem
    have hnu : ¬ S.graph.Adj a u := hend hab hub hno hminor
    have hnv : ¬ S.graph.Adj b u :=
      hend hab.symm hua (fun C hC he => hno C hC he.symm) (subdivideEdge_swap ▸ hminor)
    have hp : a.getD v ≠ b.getD v := by
      intro he
      obtain ⟨C,hC,hC',hu⟩ := S.confluent_edge_of_split_mates hi hab.ne he hua hub hau hbu
      exact hno C hC hC' hu
    have neq {x : Option A.Vertex} (hne : x ≠ u) (hn : ¬ S.graph.Adj x u) :
        x.getD v ≠ u.getD v := by
      intro he
      rcases Split.split_mates_of_project_eq he hne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hn S.first_mate_adj.symm
      · exact hn S.first_mate_adj
    have hau' := neq hua.symm hnu
    have hbu' := neq hub.symm hnv
    have hab' := (ExpansionProjection.descends_edge S hab hp).1
    by_cases old : ∃ C ∈ A.disks, C.Adj (a.getD v) (b.getD v) ∧ u.getD v ∈ C.verts
    · obtain ⟨C,hC,hCab,huC⟩ := old
      have hlift : (S.lift C).Adj a b := by
        obtain ⟨_,ha,hb⟩ := ExpansionProjection.descends_edge S hab hp
        simpa only [← ha,← hb] using S.lift_adj_of_adj C hCab
      obtain ⟨mate,hmate,he⟩ := S.exists_lift_vertex_of_projected_mem (hc C hC) huC
      have hmne : u ≠ mate := fun e => hno _ ⟨C,hC,rfl⟩ hlift (e.symm ▸ hmate)
      have hlinks := diskLinks_of_conforming_expansion hwhole fixed_mesh_connected_diskLinks
      have hNbr := S.degree_three_mate_of_nonconfluent_triple hc hi hcover hlinks he.symm hmne
        hau'.symm hbu'.symm hab.ne hau.symm hbu.symm hno' hC hmate hlift.fst_mem hlift.snd_mem
      have hset : S.graph.neighborSet mate = ({a,b,u} : Set (Option A.Vertex)) := by
        rw [hNbr]
        ext z
        simp [or_left_comm,or_comm]
      have hdeg : (S.graph.neighborSet mate).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨a,b,u,hab.ne,hua.symm,hub.symm,hset⟩
      exact ⟨_,hwhole,le_rfl,fun _ => ⟨mate,hset⟩,mate,hdeg,(cubicTwin_minor_tEdge hset).trans hminor⟩
    · obtain ⟨B,hB,hord,_,hTwin⟩ :=
        ih hab' hau'.symm hbu'.symm (fun C hC he hu => old ⟨C,hC,he,hu⟩)
          (((ExpansionProjection.ofSplit S).tEdge_minor hp).trans hminor)
      have hinc : Nat.card A.Vertex < Nat.card (Option A.Vertex) := by
        let _ := Fintype.ofFinite A.Vertex
        simp [Nat.card_eq_fintype_card]
      have hlt := hord.trans_lt hinc
      exact ⟨B,hB,hlt.le,fun he => (hlt.ne he).elim,hTwin⟩

/-- In a host with no complete minor of order seven, a weak T-edge
gives a cubic twin minor of a conforming expansion. -/
theorem fixed_mesh_tEdge_descent {V : Type} {G : SimpleGraph V} {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A)
    (hfree : ¬ HasK7Minor G)
    {a b u : A.Vertex} (hab : A.graph.Adj a b) (hua : u ≠ a) (hub : u ≠ b)
    (hno : ∀ C ∈ A.disks, C.Adj a b → u ∉ C.verts)
    (hminor : IsMinor (addEdge (subdivideEdge A.graph a b) none (some u)) G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B ∧
      ∃ v : B.Vertex, (B.graph.neighborSet v).ncard = 3 ∧ IsMinor (cubicTwin B.graph v) G := by
  obtain ⟨B,hB,_,_,hm⟩ := fixed_mesh_tEdge_descent_with_order hexp hfree hab hua hub hno hminor
  exact ⟨B,hB,hm⟩

end Paper2.Surfaces.KleinSquareMesh
