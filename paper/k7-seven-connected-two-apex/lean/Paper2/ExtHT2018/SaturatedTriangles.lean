module

public import Paper2.ExtHT2018.SplitRoutes
public import Paper2.ExtHT2018.Expansion

/-! In a split-saturated subdivision, triangular patches at vertices of
degree at least four cannot attach to the interior of two segments. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
variable (M : Subdivision F G)

private theorem branch_mem_image_top (u : U) : M.branch u ∈ (M.image ⊤).verts :=
  Or.inl ⟨u,trivial,rfl⟩

private theorem segment_mem_image_top {a b : U} (hab : F.Adj a b) :
    {z | z ∈ (M.path hab).support} ⊆ (M.image ⊤).verts :=
  fun _ hz => Or.inr ⟨a,b,hab,hz⟩

/-- A disk containing an interior point of a segment contains the entire
edge represented by that segment. -/
theorem disk_adj_of_mem_interior {C : F.Subgraph} {a b : U} (hab : F.Adj a b)
    {x : V} (hx : x ∈ (M.path hab).support) (ha : x ≠ M.branch a) (hb : x ≠ M.branch b)
    (hxC : x ∈ (M.image C).verts) : C.Adj a b := by
  rcases hxC with ⟨w,_,rfl⟩ | ⟨u,v,h,hw⟩
  · exact (M.no_inner_branch hab w hx).elim (fun e => (ha (congrArg M.branch e)).elim)
      (fun e => (hb (congrArg M.branch e)).elim)
  · have he : s(a,b) = s(u,v) := by
      by_contra hn
      obtain ⟨w,he,hw,_⟩ := M.disjoint_paths hab (C.adj_sub h) hn x hx hw
      exact hw.elim (fun e => ha (he.trans (congrArg M.branch e)))
        (fun e => hb (he.trans (congrArg M.branch e)))
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact h.symm

/-- In a triangular patch, a bridge meeting a segment internally can
attach outside that segment only if the host contains a further split. -/
theorem attachments_of_interior_in_triangle [Finite U] (hdeg : MinDegree F 4)
    (hsplit : ∀ (u : U) (S : Split F u), ¬ IsMinor S.graph G)
    {a b : U} (hab : F.Adj a b) {C : F.Subgraph} (hC : C ∈ TriangularDisks F)
    {B : G.Subgraph} (hB : IsBridge (M.image ⊤) B)
    (hBC : B.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts)
    {x : V} (hx : x ∈ (M.path hab).support) (ha : x ≠ M.branch a) (hb : x ≠ M.branch b)
    (hxB : x ∈ B.verts) :
    B.verts ∩ (M.image ⊤).verts ⊆ {y | y ∈ (M.path hab).support} := by
  have hxS := M.segment_mem_image_top hab hx
  have habC := M.disk_adj_of_mem_interior hab hx ha hb (hBC ⟨hxB,hxS⟩)
  obtain ⟨c,hac,hbc,hC'⟩ := triangle_disk_with_edge hC habC
  have hcC : c ∈ C.verts := hC'.symm ▸ (show c ∈ ({a,b,c} : Set U) from Or.inr (Or.inr rfl))
  have hac' := hC.2.2 habC.fst_mem hcC hac
  have hbc' := hC.2.2 habC.snd_mem hcC hbc
  intro y hy
  by_contra hAway
  have hya : y ≠ M.branch a := fun h => hAway (h.symm ▸ (M.path hab).start_mem_support)
  have hyb : y ≠ M.branch b := fun h => hAway (h.symm ▸ (M.path hab).end_mem_support)
  obtain ⟨p,hp⟩ := hB.exists_attachment_walk ⟨hxB,hxS⟩ hy (fun e => hAway (e ▸ hx))
  have hcirc := (M.triangle_walk hab hbc' hac'.symm).2
  have hy' := hBC hy
  rw [hC', ← hcirc, Walk.mem_verts_toSubgraph, Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hy'
  rcases hy' with (hy' | hy') | hy'
  · exact hAway hy'
  · have hx' : x ∈ (M.path hab.symm).support := by
      rwa [M.reverse hab,Walk.support_reverse,List.mem_reverse]
    obtain ⟨S,_,hS⟩ := M.split_minor_of_adjacent_segments hab.symm hbc' hac (hdeg b)
      hx' hb ha hy' hyb p hp
    exact hsplit b S hS
  · rw [M.reverse hac',Walk.support_reverse,List.mem_reverse] at hy'
    obtain ⟨S,_,hS⟩ := M.split_minor_of_adjacent_segments hab hac' hbc (hdeg a)
      hx ha hb hy' hya p hp
    exact hsplit a S hS

/-- If all bridges meeting an interior point of a segment attach within
that segment, its endpoints separate the interior from the other branch
vertices. Three-connectivity therefore rules out an interior point. -/
theorem no_inner_of_segment_bridges [Finite V] (hG : IsKConnected 3 G)
    {a b w : U} (hab : F.Adj a b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hBridge : ∀ B : {B : G.Subgraph // IsBridge (M.image ⊤) B},
      (∃ x ∈ B.val.verts, x ∈ (M.path hab).support ∧ x ≠ M.branch a ∧ x ≠ M.branch b) →
      B.val.verts ∩ (M.image ⊤).verts ⊆ {x | x ∈ (M.path hab).support}) :
    ∀ x ∈ (M.path hab).support, x = M.branch a ∨ x = M.branch b := by
  intro x hx
  by_contra! h
  let Z := ({M.branch a,M.branch b} : Set V)
  let I : Set V := {z | z ∈ (M.path hab).support} \ Z
  let touch (B : {B : G.Subgraph // IsBridge (M.image ⊤) B}) := ∃ x ∈ B.val.verts, x ∈ I
  let A : Set V := I ∪ {z | z ∉ (M.image ⊤).verts ∧ ∃ B, touch B ∧ z ∈ B.val.verts}
  let R := (A ∪ Z)ᶜ
  have hZ : Z ⊆ (M.image ⊤).verts := by
    rintro z (rfl | rfl)
    · exact M.branch_mem_image_top a
    · exact M.branch_mem_image_top b
  have hAZ : Disjoint A Z := by
    rw [Set.disjoint_left]
    rintro _ (⟨_, hn⟩ | ⟨hn, _⟩) hz
    · exact hn hz
    · exact hn (hZ hz)
  have hA : A.Nonempty := ⟨x,Or.inl ⟨hx, fun hZ => hZ.elim h.1 h.2⟩⟩
  have hwZ : M.branch w ∉ Z := fun h => h.elim (fun e => hwa (M.branch.injective e))
    (fun e => hwb (M.branch.injective e))
  have hwA : M.branch w ∉ A := fun h => h.elim
    (fun h => (M.no_inner_branch hab w h.1).elim hwa hwb)
    (fun h => h.1 (M.branch_mem_image_top w))
  have hR : R.Nonempty := ⟨M.branch w,fun h => h.elim hwA hwZ⟩
  have hEdge (B : {B : G.Subgraph // IsBridge (M.image ⊤) B})
      (ht : touch B) {y : V} (hy : y ∈ B.val.verts) (hyZ : y ∉ Z) : y ∈ A := by
    by_cases hyS : y ∈ (M.image ⊤).verts
    · obtain ⟨z,hz,hi⟩ := ht
      exact Or.inl ⟨hBridge B ⟨z,hz,hi.1,fun e => hi.2 (Or.inl e),fun e => hi.2 (Or.inr e)⟩ ⟨hy,hyS⟩,hyZ⟩
    · exact Or.inr ⟨hyS,B,ht,hy⟩
  have hno : ∀ u ∈ A, ∀ y ∈ R, ¬ G.Adj u y := by
    intro u hu y hy huy
    have hyZ : y ∉ Z := fun h => hy (Or.inr h)
    have hyA : y ∉ A := fun h => hy (Or.inl h)
    rcases hu with hu | ⟨huS,B,ht,huB⟩
    · by_cases hSeg : (M.image ⊤).Adj u y
      · obtain ⟨s,t,e,he⟩ := hSeg
        have huP := (Walk.mem_verts_toSubgraph _).mp he.fst_mem
        have heq : s(a,b) = s(s,t) := by
          by_contra hn
          obtain ⟨k,hk,hk',_⟩ := M.disjoint_paths hab e hn u hu.1 huP
          exact hu.2 (hk'.imp (fun h => hk.trans (congrArg M.branch h))
            (fun h => hk.trans (congrArg M.branch h)))
        have hyP : y ∈ (M.path hab).support := by
          have hd := (Walk.mem_verts_toSubgraph _).mp he.snd_mem
          rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact hd
          · simpa only [M.reverse hab,Walk.support_reverse,List.mem_reverse] using hd
        exact hyA (Or.inl ⟨hyP,hyZ⟩)
      · obtain ⟨B,hB⟩ := exists_bridge_of_edge (M.image ⊤) huy hSeg
        exact hyA (hEdge B ⟨u,hB.fst_mem,hu⟩ hB.snd_mem hyZ)
    · obtain ⟨B',hB'⟩ := exists_bridge_of_edge (M.image ⊤) huy (fun h => huS h.fst_mem)
      obtain ⟨B₀,_,hUnique⟩ := existsUnique_bridge_of_off_vertex (M.image ⊤) huS
      have he : B' = B := (hUnique B' hB'.fst_mem).trans (hUnique B huB).symm
      exact hyA (hEdge B ht (he ▸ hB'.snd_mem) hyZ)
  have hAR : Disjoint A R := Set.disjoint_left.mpr (fun _ h hn => hn (Or.inl h))
  have hsep : (A ∪ R)ᶜ = Z := by
    ext z
    change (¬ (z ∈ A ∨ z ∉ A ∪ Z)) ↔ z ∈ Z
    constructor
    · intro h
      by_contra hn
      exact h (Or.inr (fun h' => h'.elim (fun hA => h (Or.inl hA)) hn))
    · intro hz h
      exact h.elim (fun h => Set.disjoint_left.mp hAZ h hz) (fun hn => hn (Or.inr hz))
  have hh := hG.2 A R hA hR hAR hno
  rw [hsep, show Z.ncard = 2 from Set.ncard_pair (M.branch.injective.ne hab.ne)] at hh
  omega

end Paper2.Surfaces.HegdeThomas.Subdivision

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- If the base mesh already maximises the order of a split minor,
three-connectivity forces it to occur as a literal subgraph. Consequently
every weakly four-connected (K_7)-minor-free host in this case has a
locally planar extension. -/
theorem fixed_mesh_locallyPlanar_of_no_split_minor {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) (hfree : ¬ HasK7Minor G) (hminor : IsMinor (kleinMesh 4) G)
    (hsplit : ∀ (u : Vertex 4) (S : Split (kleinMesh 4) u), ¬ IsMinor S.graph G) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G := by
  classical
  obtain ⟨N⟩ := hminor
  obtain ⟨M⟩ := (subdivision_or_split_minor N).resolve_right (fun ⟨u,S,h⟩ => hsplit u S h)
  obtain ⟨assign,hA⟩ := fixed_mesh_bridge_assignment M hfree
  have hdeg := minDegree_of_connected (kleinMesh_fourConnected (j := 4) le_rfl)
  have hadj {a b : Vertex 4} (hab : (kleinMesh 4).Adj a b) : G.Adj (M.branch a) (M.branch b) := by
    have hW : ({a,b} : Set (Vertex 4))ᶜ.Nonempty := by
      have hc : ({a,b} : Set (Vertex 4)).ncard = 2 := Set.ncard_pair hab.ne
      rw [← Set.ncard_pos, Set.ncard_compl, hc]
      change 0 < Nat.card (Fin 4 × Fin 8) - 2
      simp
    obtain ⟨w,hw⟩ := hW
    have hwa : w ≠ a := fun h => hw (Or.inl h)
    have hwb : w ≠ b := fun h => hw (Or.inr h)
    have hf := M.no_inner_of_segment_bridges hG.1 hab hwa hwb
      (fun B ⟨x,hx,hP,ha,hb⟩ => by
        obtain ⟨C,hC,hC'⟩ := (hA B).1
        exact M.attachments_of_interior_in_triangle hdeg hsplit hab hC B.property
          (hC' ▸ (hA B).2) hP ha hb hx)
    let p := M.path hab
    have hp : ¬ p.Nil := Walk.not_nil_of_ne (M.branch.injective.ne hab.ne)
    have h := p.adj_snd hp
    have hs := List.mem_of_mem_tail (p.snd_mem_tail_support hp)
    exact (hf p.snd hs).resolve_left h.ne.symm ▸ h
  exact fixed_mesh_locallyPlanar_of_subgraph hG hfree ⟨M.branch,fun {_ _} => hadj⟩ M.branch.injective

end Paper2.Surfaces.KleinSquareMesh
