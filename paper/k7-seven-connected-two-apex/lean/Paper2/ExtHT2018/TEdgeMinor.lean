module

public import Paper2.ExtHT2018.ExpandedCliques
public import Paper2.ExtHT2018.SplitRoutes
public import Paper2.ExtHT2018.SubdividedCircuits

/-! Realise the weak T-edge obstruction with one pin in the interior
of an edge and the other end assigned to a carrier vertex. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

theorem isMinor_tEdge_of_carrier [Finite U] (M : Subdivision F G) {a b u : U}
    (hab : F.Adj a b) (hua : u ≠ a) (hub : u ≠ b)
    {x y : V} (hx : x ∈ (M.path hab).support) (hxa : x ≠ M.branch a) (hxb : x ≠ M.branch b)
    {Y : Set U} (hY : M.Carrier y Y) (hu : u ∈ Y) (hxy : x ≠ y) (p : G.Walk x y)
    (hp : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x) :
    IsMinor (addEdge (subdivideEdge F a b) none (some u)) G := by
  classical
  let E : Set (Sym2 U) := {s(a,b)}
  let M' := M.restrictEdges (deleteEdges_le E)
  have hmodel : ∃ N : MinorModel (F.deleteEdges E) G,
      (∀ i, M.branch i ∈ N.bag i ∧ N.bag i ⊆ (M'.image ⊤).verts) ∧ y ∈ N.bag u := by
    cases hY with
    | branch v he =>
      change u = v at hu
      subst v
      obtain ⟨N,hN⟩ := M'.exists_minorModel
      exact ⟨N,hN,he.symm ▸ (hN u).1⟩
    | @segment c d hcd hy hyc hyd =>
      have keep {v : U} (h : F.Adj u v) : (F.deleteEdges E).Adj u v := by
        refine deleteEdges_adj.mpr ⟨h,?_⟩
        intro he
        exact (Sym2.eq_iff.mp he).elim (fun h => hua h.1) (fun h => hub h.1)
      rcases hu with rfl | rfl
      · exact M'.exists_minorModel_at_end (keep hcd) hy hyd
      · have hy' : y ∈ (M.path hcd.symm).support := by rwa [M.reverse hcd,Walk.support_reverse,List.mem_reverse]
        exact M'.exists_minorModel_at_end (keep hcd.symm) hy' hyc
  obtain ⟨N,hN,hyN⟩ := hmodel
  let l := ((M.path hab).takeUntil x hx).reverse
  let r := (M.path hab).dropUntil x hx
  let K : Set V := {z | z ∈ l.dropLast.support} ∪
    ({z | z ∈ r.dropLast.support} ∪ {z | z ∈ p.dropLast.support})
  have hcK : (G.induce K).Connected :=
    induce_union_connected l.dropLast.connected_induce_support.preconnected
      (induce_union_connected r.dropLast.connected_induce_support.preconnected
        p.dropLast.connected_induce_support.preconnected
        ⟨x,r.dropLast.start_mem_support,p.dropLast.start_mem_support⟩).preconnected
      ⟨x,l.dropLast.start_mem_support,Or.inl r.dropLast.start_mem_support⟩
  have hsub : (M'.image ⊤).verts ⊆ (M.image ⊤).verts := by
    rintro z (⟨t,_,rfl⟩ | ⟨s,t,h,hz⟩)
    · exact Or.inl ⟨t,trivial,rfl⟩
    · exact Or.inr ⟨s,t,(deleteEdges_le E) h,hz⟩
  have hdis (i : U) : Disjoint K (N.bag i) := by
    rw [Set.disjoint_left]
    intro z hz hn
    have hmem := (hN i).2 hn
    rcases hz with hz | hz | hz
    · have hl := support_prefix_mem l hxa hz
      have hl' : z ∈ ((M.path hab).takeUntil x hx).support := by
        simpa only [l,Walk.support_reverse,List.mem_reverse] using hl
      exact M.exterior_internal hab E rfl ((M.path hab).support_takeUntil_subset_support hx hl')
        (support_prefix_ne_end _ ((M.isPath hab).takeUntil hx).reverse hxa hz)
        (fun h => take_excludes_end (M.path hab) (M.isPath hab) hx hxb (h ▸ hl')) hmem
    · have hr : z ∈ ((M.path hab).dropUntil x hx).support := support_prefix_mem r hxb hz
      exact M.exterior_internal hab E rfl ((M.path hab).support_dropUntil_subset_support hx hr)
        (fun h => drop_excludes_start (M.path hab) (M.isPath hab) hx hxa (h ▸ hr))
        (support_prefix_ne_end _ ((M.isPath hab).dropUntil hx) hxb hz) hmem
    · have he := hp z hz (hsub hmem)
      exact M.exterior_internal hab E rfl hx hxa hxb (he ▸ hmem)
  let bag : Option U → Set V
    | none => K
    | some i => N.bag i
  have con_a : ∃ w ∈ bag none, ∃ z ∈ bag (some a), G.Adj w z :=
    ⟨l.penultimate,Or.inl l.dropLast.end_mem_support,M.branch a,(hN a).1,
      l.adj_penultimate (Walk.not_nil_of_ne hxa)⟩
  have con_b : ∃ w ∈ bag none, ∃ z ∈ bag (some b), G.Adj w z :=
    ⟨r.penultimate,Or.inr (Or.inl r.dropLast.end_mem_support),M.branch b,(hN b).1,
      r.adj_penultimate (Walk.not_nil_of_ne hxb)⟩
  have con_u : ∃ w ∈ bag none, ∃ z ∈ bag (some u), G.Adj w z :=
    ⟨p.penultimate,Or.inr (Or.inr p.dropLast.end_mem_support),y,hyN,
      p.adj_penultimate (Walk.not_nil_of_ne hxy)⟩
  have rev {i j : Option U} (h : ∃ w ∈ bag i, ∃ z ∈ bag j, G.Adj w z) :
      ∃ w ∈ bag j, ∃ z ∈ bag i, G.Adj w z := by
    obtain ⟨w,hw,z,hz,h⟩ := h
    exact ⟨z,hz,w,hw,h.symm⟩
  refine ⟨{ bag := bag, connected := ?_, disjoint := ?_, contact := ?_ }⟩
  · intro i
    cases i with
    | none => exact hcK
    | some i => exact N.connected i
  · intro i j hne
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact hdis _
    · exact (hdis _).symm
    · exact N.disjoint (fun h => hne (congrArg some h))
  · intro i j h
    rcases h with h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rcases h with ⟨_,(⟨c,d,hcd,he,rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩) |
        (⟨c,d,hcd,he,rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩)⟩
      · exact N.contact (deleteEdges_adj.mpr ⟨hcd,he⟩)
      · exact con_a
      · exact con_b
      · exact N.contact (deleteEdges_adj.mpr ⟨hcd.symm,fun h => he (Sym2.eq_swap.trans h)⟩)
      · exact rev (i := none) (j := some a) con_a
      · exact rev (i := none) (j := some b) con_b
    · exact con_u
    · exact rev (i := none) (j := some u) con_u

end Paper2.Surfaces.HegdeThomas.Subdivision

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

theorem subdivideEdge_swap {a b : U} : subdivideEdge F a b = subdivideEdge F b a := by
  ext x y
  simp [subdivideEdge,SimpleGraph.fromRel,Sym2.eq_swap,or_comm]

/-- A T-edge whose other end is adjacent to an endpoint of degree at
least four yields a further split at that endpoint. -/
theorem split_minor_of_tEdge_at_large_endpoint [Finite U] {a b u : U}
    (hab : F.Adj a b) (hau : F.Adj a u) (hbu : b ≠ u)
    (hdeg : 4 ≤ (F.neighborSet a).ncard) :
    ∃ S : Split F a, IsMinor S.graph (addEdge (subdivideEdge F a b) none (some u)) := by
  classical
  let P : Set U := {b,u}
  have hsub : P ⊆ F.neighborSet a := by rintro _ (rfl | rfl); exacts [hab,hau]
  have hP : P.ncard = 2 := Set.ncard_pair hbu
  have hsize : 2 ≤ (F.neighborSet a \ P).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hsub
    omega
  have hsnd : F.neighborSet a \ (F.neighborSet a \ P) = P := by
    ext c
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,fun h => ⟨hsub h,fun hn => hn.2 h⟩⟩
  let S : Split F a := ⟨F.neighborSet a \ P,fun _ h => h.1,hsize,hsnd.symm ▸ hP.ge⟩
  let T := addEdge (subdivideEdge F a b) none (some u)
  have new {c : U} (hc : c = a ∨ c = b) : T.Adj none (some c) :=
    Or.inl ⟨fun e => Option.some_ne_none _ e.symm,
      Or.inl (Or.inr ⟨rfl,hc.imp (congrArg some) (congrArg some)⟩)⟩
  have added : T.Adj none (some u) :=
    Or.inr ⟨fun e => Option.some_ne_none _ e.symm,Or.inl ⟨rfl,rfl⟩⟩
  have uncut {c d : U} (h : F.Adj c d) (he : s(c,d) ≠ s(a,b)) : T.Adj (some c) (some d) :=
    Or.inl ⟨fun e => h.ne (Option.some.inj e),Or.inl (Or.inl ⟨c,d,h,he,rfl,rfl⟩)⟩
  have at_a {c : U} (hac : F.Adj a c) : T.Adj (S.endpoint a c) (S.endpoint c a) := by
    rw [S.endpoint_of_ne hac.ne.symm]
    by_cases h : c ∈ P
    · have hn : c ∉ S.first := fun h' => h'.2 h
      rw [show S.endpoint a c = none from ite_eq_left ⟨rfl,hn⟩]
      rcases h with rfl | rfl
      · exact new (Or.inr rfl)
      · exact added
    · rw [S.endpoint_of_first ⟨hac,h⟩]
      exact uncut hac (fun he => (Sym2.eq_iff.mp he).elim
        (fun h' => h (Or.inl h'.2)) (fun h' => hab.ne h'.1))
  have old {c d : U} (h : F.Adj c d) : T.Adj (S.endpoint c d) (S.endpoint d c) := by
    by_cases hc : c = a
    · subst c
      exact at_a h
    · by_cases hd : d = a
      · subst d
        exact (at_a h.symm).symm
      · rw [S.endpoint_of_ne hc,S.endpoint_of_ne hd]
        exact uncut h (fun he => (Sym2.eq_iff.mp he).elim (fun h => hc h.1) (fun h => hd h.2))
  let f : S.graph →g T := ⟨id,fun {_ _} h => by
    rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_,⟨c,d,h,rfl,rfl⟩ | ⟨c,d,h,rfl,rfl⟩⟩
    · exact h.elim
    · exact (new (Or.inl rfl)).symm
    · exact new (Or.inl rfl)
    · exact old h
    · exact (old h).symm⟩
  exact ⟨S,⟨MinorModel.ofHom f Function.injective_id⟩⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {G : SimpleGraph V}

private theorem reversed_clean_path {S : G.Subgraph} {x y : V} (hne : x ≠ y)
    (p : G.Walk x y) (hp : p.IsPath)
    (h : ∀ z ∈ p.dropLast.support, z ∈ S.verts → z = x) :
    ∀ z ∈ p.reverse.dropLast.support, z ∈ S.verts → z = y := by
  intro z hz hzS
  by_contra hn
  have hz' := Subdivision.support_prefix_mem _ hne.symm hz
  rw [Walk.support_reverse,List.mem_reverse,← Walk.support_dropLast_concat (Walk.not_nil_of_ne hne),
    List.mem_append] at hz'
  have hz₀ := h z (hz'.resolve_right (fun h => hn (List.mem_singleton.mp h))) hzS
  exact Subdivision.support_prefix_ne_end _ hp.reverse hne.symm hz hz₀

/-- On a subdivision of any conforming expansion of the fixed mesh,
every jump yields a complete minor of order seven or a weak T-edge
minor of the expansion. -/
theorem fixed_mesh_expansion_jump_or_tEdge {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (M : Subdivision A.graph G) {x y : V} (hxS : x ∈ (M.image ⊤).verts)
    (hyS : y ∈ (M.image ⊤).verts) (hxy : x ≠ y) (p : G.Walk x y) (hpath : p.IsPath)
    (hp : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x)
    (hjump : ¬ Confluent (M.image '' A.disks) x y) :
    HasK7Minor G ∨ ∃ a b u, A.graph.Adj a b ∧ u ≠ a ∧ u ≠ b ∧
      (∀ C ∈ A.disks, C.Adj a b → u ∉ C.verts) ∧
      IsMinor (addEdge (subdivideEdge A.graph a b) none (some u)) G := by
  classical
  obtain ⟨hfinite,_⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  have hcover := (circuit_double_cover_of_expansion hexp
    (triangular_disks (j := 4) le_rfl).1 (triangular_disks (j := 4) le_rfl).2.1).2
  have covered {a b : A.Vertex} (hab : A.graph.Adj a b) : ∃ C ∈ A.disks, C.Adj a b := by
    obtain ⟨C,D,_,hCD⟩ := Set.ncard_eq_two.mp (hcover s(a,b) hab)
    have h : C ∈ {D ∈ A.disks | s(a,b) ∈ D.edgeSet} := by rw [hCD]; exact Or.inl rfl
    exact ⟨C,h.1,h.2⟩
  have obstruction {a b u : A.Vertex} (hab : A.graph.Adj a b) {s t : V}
      (hs : s ∈ (M.path hab).support) (hsa : s ≠ M.branch a) (hsb : s ≠ M.branch b)
      {Y : Set A.Vertex} (hY : M.Carrier t Y) (hu : u ∈ Y) (hne : s ≠ t) (q : G.Walk s t)
      (hq : ∀ z ∈ q.dropLast.support, z ∈ (M.image ⊤).verts → z = s)
      (hno : ∀ C ∈ A.disks, C.Adj a b → u ∉ C.verts) :
      ∃ a b u, A.graph.Adj a b ∧ u ≠ a ∧ u ≠ b ∧
        (∀ C ∈ A.disks, C.Adj a b → u ∉ C.verts) ∧
        IsMinor (addEdge (subdivideEdge A.graph a b) none (some u)) G := by
    obtain ⟨C,hC,hCab⟩ := covered hab
    have hua : u ≠ a := fun h => hno C hC hCab (h.symm ▸ hCab.fst_mem)
    have hub : u ≠ b := fun h => hno C hC hCab (h.symm ▸ hCab.snd_mem)
    exact ⟨a,b,u,hab,hua,hub,hno,M.isMinor_tEdge_of_carrier hab hua hub hs hsa hsb hY hu hne q hq⟩
  have hrev := reversed_clean_path hxy p hpath hp
  obtain ⟨X,hX⟩ := M.exists_carrier hxS
  obtain ⟨Y,hY⟩ := M.exists_carrier hyS
  cases hX with
  | branch a ha =>
    cases hY with
    | branch b hb =>
      subst x
      subst y
      have hn : ¬ Confluent A.disks a b := by
        rintro ⟨C,hC,ha,hb⟩
        exact hjump ⟨M.image C,⟨C,hC,rfl⟩,(M.branch_mem_image_iff C a).mpr ha,
          (M.branch_mem_image_iff C b).mpr hb⟩
      exact Or.inl (fixed_mesh_K7_of_expansion_carrier_jump hexp M
        (.branch a rfl) (.branch b rfl) rfl rfl (fun h => hxy (congrArg M.branch h)) hn hxy p hp)
    | @segment b c hbc hy hyb hyc =>
      refine Or.inr (obstruction hbc hy hyb hyc (.branch a ha) rfl hxy.symm p.reverse hrev ?_)
      intro C hC he hCa
      exact hjump ⟨M.image C,⟨C,hC,rfl⟩,ha.symm ▸ (M.branch_mem_image_iff C a).mpr hCa,
        Or.inr ⟨b,c,he,hy⟩⟩
  | @segment a b hab hx hxa hxb =>
    cases hY with
    | branch c hc =>
      refine Or.inr (obstruction hab hx hxa hxb (.branch c hc) rfl hxy p hp ?_)
      intro C hC he hCc
      exact hjump ⟨M.image C,⟨C,hC,rfl⟩,Or.inr ⟨a,b,he,hx⟩,
        hc.symm ▸ (M.branch_mem_image_iff C c).mpr hCc⟩
    | @segment c d hcd hy hyc hyd =>
      have hn : ∀ C ∈ A.disks, C.Adj a b → ¬ C.Adj c d :=
        fun C hC h₁ h₂ => hjump ⟨M.image C,⟨C,hC,rfl⟩,Or.inr ⟨a,b,h₁,hx⟩,Or.inr ⟨c,d,h₂,hy⟩⟩
      have hne : s(a,b) ≠ s(c,d) := by
        obtain ⟨C,hC,h₁⟩ := covered hab
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hn C hC h₁ h₁
        · exact hn C hC h₁ h₁.symm
      apply Or.inr
      rcases fixed_mesh_expansion_unshared_edge_pair hexp hab hcd hne hn with h | h | h | h
      · exact obstruction hcd hy hyc hyd (.segment hab hx hxa hxb) (Or.inl rfl) hxy.symm p.reverse hrev h
      · exact obstruction hcd hy hyc hyd (.segment hab hx hxa hxb) (Or.inr rfl) hxy.symm p.reverse hrev h
      · exact obstruction hab hx hxa hxb (.segment hcd hy hyc hyd) (Or.inl rfl) hxy p hp h
      · exact obstruction hab hx hxa hxb (.segment hcd hy hyc hyd) (Or.inr rfl) hxy p hp h

/-- In a split-saturated subdivision, a surviving weak T-edge can
meet an adjacent endpoint of the subdivided edge only at degree three. -/
theorem fixed_mesh_tEdge_degrees_of_no_split {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hsplit : ∀ (v : A.Vertex) (S : Split A.graph v), ¬ IsMinor S.graph G)
    {a b u : A.Vertex} (hab : A.graph.Adj a b) (hua : u ≠ a) (hub : u ≠ b)
    (hminor : IsMinor (addEdge (subdivideEdge A.graph a b) none (some u)) G) :
    (A.graph.Adj a u → (A.graph.neighborSet a).ncard = 3) ∧
      (A.graph.Adj b u → (A.graph.neighborSet b).ncard = 3) := by
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun a => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) a)
  obtain ⟨hfinite,hdeg⟩ := finite_minDegree_of_expansion hexp hmin
  have endpoint {a b u : A.Vertex} (hab : A.graph.Adj a b) (hau : A.graph.Adj a u) (hbu : b ≠ u)
      (hM : IsMinor (addEdge (subdivideEdge A.graph a b) none (some u)) G) :
      (A.graph.neighborSet a).ncard = 3 := by
    have ha : 3 ≤ (A.graph.neighborSet a).ncard := hdeg a
    by_contra hn
    obtain ⟨S,hS⟩ := split_minor_of_tEdge_at_large_endpoint hab hau hbu (by omega)
    exact hsplit a S (hS.trans hM)
  exact ⟨fun h => endpoint hab h hub.symm hminor,
    fun h => endpoint hab.symm h hua.symm (subdivideEdge_swap ▸ hminor)⟩

end Paper2.Surfaces.KleinSquareMesh
