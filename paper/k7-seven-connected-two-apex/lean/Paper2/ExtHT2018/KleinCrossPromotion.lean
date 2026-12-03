module

public import Paper2.ExtHT2018.BranchCrossDescent
public import Paper2.ExtHT2018.CrossMatching
public import Paper2.ExtHT2018.FreeCrossPromotion

/-! A free cross on a conforming Klein rim of at least four segments
promotes to a branch cross. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

private theorem indexed_cross_feet {V : Type} {G : SimpleGraph V} {T : List V} (hT : T.Nodup)
    {a b c d : V} {p : G.Walk a c} {q : G.Walk b d} (h : GraphMinor.HP25.IsCrossing G T p q) :
    ∃ f : Fin 4 ↪ V, f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ ∀ i, f i ∈ T := by
  obtain ⟨⟨i,j,k,l,hij,hjk,hkl,ha,hb,hc,hd⟩,_,_,_⟩ := h
  let v : Fin 4 → V := ![a,b,c,d]
  let idx : Fin 4 → ℕ := ![i,j,k,l]
  have hinc : StrictMono idx := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [idx] <;> omega
  have hget (m : Fin 4) : T[idx m]? = some (v m) := by
    fin_cases m <;> assumption
  have hinj : Function.Injective v := by
    intro m n h
    exact hinc.injective ((hT.getElem?_inj (List.getElem?_eq_some_iff.mp (hget m)).1).mp
      ((hget m).trans (h.symm ▸ (hget n).symm)))
  exact ⟨⟨v,hinj⟩,rfl,rfl,rfl,rfl,fun i => List.mem_iff_getElem?.mpr ⟨idx i,hget i⟩⟩

/-- A free cross on any lifted Klein rim of at least four segments
forces a complete minor of order seven. -/
theorem fixed_mesh_K7_of_free_expansion_cross {V : Type} [Finite V] {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hG : WeaklyFourConnected G) (M : Subdivision A.graph G)
    {C : A.graph.Subgraph} (hCD : C ∈ A.disks) (hcard : 4 ≤ C.verts.ncard)
    (f : Fin 4 ↪ V) (hface : ∀ i, f i ∈ (M.image C).verts)
    (hcyc : CyclicFour (M.image C) (f 0) (f 1) (f 2) (f 3))
    (hF1 : ∀ ⦃a b⦄ (e : C.Adj a b),
      ¬ (f 0 ∈ (M.path (C.adj_sub e)).support ∧ f 2 ∈ (M.path (C.adj_sub e)).support) ∧
      ¬ (f 1 ∈ (M.path (C.adj_sub e)).support ∧ f 3 ∈ (M.path (C.adj_sub e)).support))
    (hF2 : ∀ ⦃a b c⦄ (e : C.Adj a b) (e' : C.Adj a c), b ≠ c →
      ∃ i, f i ∉ (M.path (C.adj_sub e)).support ∧ f i ∉ (M.path (C.adj_sub e')).support)
    (p : G.Walk (f 0) (f 2)) (q : G.Walk (f 1) (f 3)) (hp : p.IsPath) (hq : q.IsPath)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = f 0 ∨ t = f 2)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = f 1 ∨ t = f 3)
    (hpq : p.support.Disjoint q.support) : HasK7Minor G := by
  classical
  obtain ⟨hfinite,hcircuits⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  let _ : Finite A.Vertex := hfinite
  let _ : LinearOrder A.Vertex := LinearOrder.lift' (Finite.equivFin A.Vertex)
    (Finite.equivFin A.Vertex).injective
  have hC := hcircuits C hCD
  obtain ⟨B,g,hB,hg⟩ := M.exists_free_cross_matching hC hcard f hface hF1 hF2
  obtain ⟨g',hcycle,hminor⟩ := M.exists_branch_cross_minor_of_matching hC f hface hcyc B g hB hg
    p q hp hq hpS hqS hpq
  exact fixed_mesh_K7_of_branch_cross hexp hG ⟨C,hCD,g' 0,g' 1,g' 2,g' 3,hcycle,hminor⟩

/-- Read a free cross from the chosen traversal of a lifted Klein face,
then promote it to the branch rim. -/
theorem fixed_mesh_K7_of_free_expansion_cross_walk {V : Type} [Finite V] {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hG : WeaklyFourConnected G) (M : Subdivision A.graph G)
    {C : A.graph.Subgraph} (hCD : C ∈ A.disks) (hcard : 4 ≤ C.verts.ncard)
    {r : V} (R : G.Walk r r) (hR : R.IsCycle) (hRC : R.toSubgraph = M.image C)
    {x y z w : V} (p : G.Walk x z) (q : G.Walk y w)
    (hcross : GraphMinor.HP25.IsCrossing G R.support.dropLast p q)
    (hF1 : ∀ ⦃a b⦄ (e : C.Adj a b),
      ¬ (x ∈ (M.path (C.adj_sub e)).support ∧ z ∈ (M.path (C.adj_sub e)).support) ∧
      ¬ (y ∈ (M.path (C.adj_sub e)).support ∧ w ∈ (M.path (C.adj_sub e)).support))
    (hF2 : ∀ ⦃a b c⦄ (e : C.Adj a b) (e' : C.Adj a c), b ≠ c →
      ∃ t ∈ ({x,y,z,w} : Set V),
        t ∉ (M.path (C.adj_sub e)).support ∧ t ∉ (M.path (C.adj_sub e')).support)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = z)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = y ∨ t = w) : HasK7Minor G := by
  obtain ⟨f,hx,hy,hz,hw,hmem⟩ := indexed_cross_feet hR.nodup_dropLast_support hcross
  subst x y z w
  have hface (i : Fin 4) : f i ∈ (M.image C).verts := hRC ▸
    (Walk.mem_verts_toSubgraph R).mpr (List.mem_of_mem_dropLast (hmem i))
  have hF2' {a b c : A.Vertex} (e : C.Adj a b) (e' : C.Adj a c) (hne : b ≠ c) :
      ∃ i, f i ∉ (M.path (C.adj_sub e)).support ∧ f i ∉ (M.path (C.adj_sub e')).support := by
    obtain ⟨t,ht,ht'⟩ := hF2 e e' hne
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨0,ht'⟩
    · exact ⟨1,ht'⟩
    · exact ⟨2,ht'⟩
    · exact ⟨3,ht'⟩
  have hcyc := hRC ▸ cyclicFour_of_cross_on_cycle_walk R hR p q hcross
  exact fixed_mesh_K7_of_free_expansion_cross hexp hG M hCD hcard f hface hcyc hF1
    (fun _ _ _ e e' hn => hF2' e e' hn) p q
    hcross.2.1.1 hcross.2.2.1.1 hpS hqS hcross.2.2.2

end Paper2.Surfaces.KleinSquareMesh
