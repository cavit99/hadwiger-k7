module

public import Paper2.ExtHT2018.DiskIntersections
public import Paper2.ExtHT2018.ExpansionBridge

/-! Configurations of two segments with no common disk reduce to a
vertex and segment with no common disk. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

theorem injOn_clique_of_three [Finite V] (P : ExpansionProjection F H)
    (hT : ∀ a, (H.induce {z | P.project z = a}).IsAcyclic)
    {K : Set V} (hK : H.IsClique K) (h₃ : 3 ≤ K.ncard) : Set.InjOn P.project K := by
  classical
  intro x hx y hy hxy
  by_contra hne
  have hn : ¬ K ⊆ ({x,y} : Set V) := by
    intro h
    have h' := Set.ncard_le_ncard h
    rw [Set.ncard_pair hne] at h'
    omega
  obtain ⟨z,hz,h'⟩ := Set.not_subset.mp hn
  have hzx : z ≠ x := fun h => h' (Or.inl h)
  have hzy : z ≠ y := fun h => h' (Or.inr h)
  have hxy' := hK hx hy hne
  have hzx' := hK hz hx hzx
  have hzy' := hK hz hy hzy
  by_cases he : P.project z = P.project x
  · let a := P.project x
    let T := H.induce {w | P.project w = a}
    let u : {w | P.project w = a} := ⟨x,rfl⟩
    let v : {w | P.project w = a} := ⟨y,hxy.symm⟩
    let w : {w | P.project w = a} := ⟨z,he⟩
    have huv : T.Adj u v := hxy'
    have hvw : T.Adj v w := hzy'.symm
    have hwu : T.Adj w u := hzx'
    have ptri : (Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      simp [Walk.isPath_def,huv.ne,huv.ne.symm,hvw.ne,hwu.ne,hwu.ne.symm]
    exact hT a _ ptri
  · exact hne (P.unique_contact hzx' hzy' rfl hxy he).2

end Paper2.Surfaces.HegdeThomas.ExpansionProjection

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- Expanding the fixed mesh by conforming splits cannot create a
complete subgraph of order four. -/
theorem fixed_mesh_expansion_clique_le_three {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {K : Set A.Vertex} (hK : A.graph.IsClique K) : K.ncard ≤ 3 := by
  by_contra! hn
  obtain ⟨P,hP⟩ := exists_expansionProjection_trees hexp
  obtain ⟨hfinite,_⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  have hi := P.injOn_clique_of_three (fun a => (hP a).2) hK (by omega)
  have hclique : (kleinMesh 4).IsClique (P.project '' K) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne
    exact P.adj_of_ne (hK ha hb (fun h => hne (congrArg P.project h))) hne
  obtain ⟨C,hC,hsub,_⟩ := clique_in_triangular_disk le_rfl _ hclique
  have h := Set.ncard_le_ncard hsub
  rw [hi.ncard_image,hC.2.1] at h
  omega

/-- If two different edges of the fixed mesh expansion share no disk,
some endpoint has no common disk with the other edge. This is the
edge-pair reduction in Hegde–Thomas Lemma 5.1. -/
theorem fixed_mesh_expansion_unshared_edge_pair {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {a b c d : A.Vertex} (hab : A.graph.Adj a b) (hcd : A.graph.Adj c d)
    (he : s(a,b) ≠ s(c,d))
    (hno : ∀ C ∈ A.disks, C.Adj a b → ¬ C.Adj c d) :
    (∀ C ∈ A.disks, C.Adj c d → a ∉ C.verts) ∨
    (∀ C ∈ A.disks, C.Adj c d → b ∉ C.verts) ∨
    (∀ C ∈ A.disks, C.Adj a b → c ∉ C.verts) ∨
    (∀ C ∈ A.disks, C.Adj a b → d ∉ C.verts) := by
  classical
  by_contra! h
  obtain ⟨⟨Ca,hCa,hCacd,ha⟩,⟨Cb,hCb,hCbcd,hb⟩,
    ⟨Cc,hCc,hCcab,hc⟩,Cd,hCd,hCdab,hd⟩ := h
  have hinter := diskIntersections_of_expansion hexp triangular_diskIntersections
  have hic {S T : A.graph.Subgraph} (hT : T ∈ A.disks)
      (hScd : S.Adj c d) (hTab : T.Adj a b) : S ≠ T :=
    fun e => hno T hT hTab (e ▸ hScd)
  have hac : a ≠ c := by
    intro h
    have hbd : b ≠ d := fun e => he (Sym2.eq_iff.mpr (Or.inl ⟨h,e⟩))
    subst c
    have hne := hic hCd hCbcd hCdab
    obtain ⟨_,_,honly⟩ := hinter hCb hCd hne hab.ne
      ⟨hCbcd.fst_mem,hCdab.fst_mem⟩ ⟨hb,hCdab.snd_mem⟩
    exact (honly d ⟨hCbcd.snd_mem,hd⟩).elim hcd.ne.symm hbd.symm
  have had : a ≠ d := by
    intro h
    have hbc : b ≠ c := fun e => he (Sym2.eq_iff.mpr (Or.inr ⟨h,e⟩))
    subst d
    obtain ⟨_,_,honly⟩ := hinter hCb hCc (hic hCc hCbcd hCcab) hab.ne
      ⟨hCbcd.snd_mem,hCcab.fst_mem⟩ ⟨hb,hCcab.snd_mem⟩
    exact (honly c ⟨hCbcd.fst_mem,hc⟩).elim hcd.ne hbc.symm
  have hbc : b ≠ c := by
    intro h
    subst c
    obtain ⟨_,_,honly⟩ := hinter hCa hCd (hic hCd hCacd hCdab) hab.ne
      ⟨ha,hCdab.fst_mem⟩ ⟨hCacd.fst_mem,hCdab.snd_mem⟩
    exact (honly d ⟨hCacd.snd_mem,hd⟩).elim had.symm hcd.ne.symm
  have hbd : b ≠ d := by
    intro h
    subst d
    obtain ⟨_,_,honly⟩ := hinter hCa hCc (hic hCc hCacd hCcab) hab.ne
      ⟨ha,hCcab.fst_mem⟩ ⟨hCacd.snd_mem,hCcab.snd_mem⟩
    exact (honly c ⟨hCacd.fst_mem,hc⟩).elim hac.symm hcd.ne
  have hac' := Ca.adj_sub (hinter hCa hCc (hic hCc hCacd hCcab) hac
    ⟨ha,hCcab.fst_mem⟩ ⟨hCacd.fst_mem,hc⟩).1
  have had' := Ca.adj_sub (hinter hCa hCd (hic hCd hCacd hCdab) had
    ⟨ha,hCdab.fst_mem⟩ ⟨hCacd.snd_mem,hd⟩).1
  have hbc' := Cb.adj_sub (hinter hCb hCc (hic hCc hCbcd hCcab) hbc
    ⟨hb,hCcab.snd_mem⟩ ⟨hCbcd.fst_mem,hc⟩).1
  have hbd' := Cb.adj_sub (hinter hCb hCd (hic hCd hCbcd hCdab) hbd
    ⟨hb,hCdab.snd_mem⟩ ⟨hCbcd.snd_mem,hd⟩).1
  have hclique : A.graph.IsClique ({a,b,c,d} : Set A.Vertex) := by
    rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl) hv
    all_goals first
      | exact (hv rfl).elim
      | exact hab | exact hab.symm
      | exact hac' | exact hac'.symm
      | exact had' | exact had'.symm
      | exact hbc' | exact hbc'.symm
      | exact hbd' | exact hbd'.symm
      | exact hcd | exact hcd.symm
  have hcard := fixed_mesh_expansion_clique_le_three hexp hclique
  rw [Set.ncard_insert_of_notMem (by simp [hab.ne,hac,had]),
    Set.ncard_insert_of_notMem (by simp [hbc,hbd]),Set.ncard_pair hcd.ne] at hcard
  omega

end Paper2.Surfaces.KleinSquareMesh
