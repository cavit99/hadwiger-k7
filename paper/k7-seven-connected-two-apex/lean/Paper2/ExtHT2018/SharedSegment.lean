module

public import Paper2.ExtHT2018.DiskIntersections
public import Paper2.ExtHT2018.SaturatedTriangles
public import Paper2.ExtHT2018.SegmentProjection
public import Paper2.ExtHT2018.RigidBridges
public import Paper2.ExtHT2018.SubdividedCircuits

/-! A facial path whose feet use distinct segments identifies its face. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
variable (M : Subdivision F G) {D : Disks F}

private theorem support_of_carrier_subset {x : V} {A : Set U} {a b : U} (e : F.Adj a b)
    (h : M.Carrier x A) (hsub : A ⊆ {a,b}) : x ∈ (M.path e).support := by
  cases h with
  | branch u he =>
    rcases hsub (show u ∈ ({u} : Set U) from rfl) with rfl | rfl
    · exact he.symm ▸ (M.path e).start_mem_support
    · exact he.symm ▸ (M.path e).end_mem_support
  | @segment u v huv hf _ _ =>
    rcases hsub (show u ∈ ({u,v} : Set U) from Or.inl rfl) with rfl | rfl <;>
      rcases hsub (show v ∈ ({u,v} : Set U) from Or.inr rfl) with rfl | rfl
    · exact (huv.ne rfl).elim
    · exact hf
    · simpa only [M.reverse e,Walk.support_reverse,List.mem_reverse] using hf
    · exact (huv.ne rfl).elim

/-- Two distinct common vertices of lifted faces lie on a segment
common to their two underlying faces. -/
theorem exists_shared_facial_segment (hD : DiskIntersections D) {C E : F.Subgraph}
    (hC : C ∈ D) (hE : E ∈ D) (hCE : C ≠ E) {x y : V} (hxy : x ≠ y)
    (hx : x ∈ (M.image C).verts ∩ (M.image E).verts)
    (hy : y ∈ (M.image C).verts ∩ (M.image E).verts) :
    ∃ (a b : U) (e : C.Adj a b), E.Adj a b ∧
      x ∈ (M.path (C.adj_sub e)).support ∧ y ∈ (M.path (C.adj_sub e)).support := by
  obtain ⟨A,hA⟩ := M.exists_carrier ((M.image_le_top C).1 hx.1)
  obtain ⟨B,hB⟩ := M.exists_carrier ((M.image_le_top C).1 hy.1)
  have hA' : A ⊆ C.verts ∩ E.verts := fun _ h =>
    ⟨hA.subset_of_mem_image hx.1 h,hA.subset_of_mem_image hx.2 h⟩
  have hB' : B ⊆ C.verts ∩ E.verts := fun _ h =>
    ⟨hB.subset_of_mem_image hy.1 h,hB.subset_of_mem_image hy.2 h⟩
  have get {a b : U} (hne : a ≠ b) (ha : a ∈ C.verts ∩ E.verts) (hb : b ∈ C.verts ∩ E.verts) :
      ∃ (a b : U) (e : C.Adj a b), E.Adj a b ∧
        x ∈ (M.path (C.adj_sub e)).support ∧ y ∈ (M.path (C.adj_sub e)).support := by
    obtain ⟨e,e',h⟩ := hD hC hE hCE hne ha hb
    exact ⟨a,b,e,e',M.support_of_carrier_subset (C.adj_sub e) hA (fun z hz => h z (hA' hz)),
      M.support_of_carrier_subset (C.adj_sub e) hB (fun z hz => h z (hB' hz))⟩
  cases hA with
  | branch a ha =>
    cases hB with
    | branch b hb =>
      have hn : a ≠ b := fun h => hxy (ha.trans ((congrArg M.branch h).trans hb.symm))
      exact get hn (hA' rfl) (hB' rfl)
    | @segment a b h _ _ _ => exact get h.ne (hB' (Or.inl rfl)) (hB' (Or.inr rfl))
  | @segment a b h _ _ _ => exact get h.ne (hA' (Or.inl rfl)) (hA' (Or.inr rfl))

/-- If two feet on a face do not lie on a common facial segment, a
clean path between them belongs to a bridge assigned to that face. -/
theorem clean_path_in_assigned_bridge (hD : DiskIntersections D)
    {C : F.Subgraph} (hC : C ∈ D)
    (assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ M.image '' D ∧ B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts)
    {x y : V} (hx : x ∈ (M.image C).verts) (hy : y ∈ (M.image C).verts) (hne : x ≠ y)
    (hpair : ∀ ⦃a b⦄ (e : C.Adj a b), ¬ (x ∈ (M.path (C.adj_sub e)).support ∧
      y ∈ (M.path (C.adj_sub e)).support))
    {p : G.Walk x y} (hp : p.IsPath)
    (hclean : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = y)
    (hoff : ¬ (M.image ⊤).Adj x y) :
    ∃ B : {B : G.Subgraph // IsBridge (M.image ⊤) B}, assign B = M.image C ∧ p.toSubgraph ≤ B.val := by
  classical
  have hxS := (M.image_le_top C).1 hx
  have hyS := (M.image_le_top C).1 hy
  have label (B : {B : G.Subgraph // IsBridge (M.image ⊤) B}) (hB : p.toSubgraph ≤ B.val) :
      assign B = M.image C := by
    obtain ⟨E,hE,he⟩ := (hAssign B).1
    have hxE : x ∈ (M.image E).verts := he.symm ▸ (hAssign B).2
      ⟨hB.1 ((Walk.mem_verts_toSubgraph p).mpr p.start_mem_support),hxS⟩
    have hyE : y ∈ (M.image E).verts := he.symm ▸ (hAssign B).2
      ⟨hB.1 ((Walk.mem_verts_toSubgraph p).mpr p.end_mem_support),hyS⟩
    by_cases h : C = E
    · exact he.symm.trans (congrArg M.image h.symm)
    · obtain ⟨_,_,e,_,hx',hy'⟩ := M.exists_shared_facial_segment hD hC hE h hne ⟨hx,hxE⟩ ⟨hy,hyE⟩
      exact (hpair e ⟨hx',hy'⟩).elim
  have hn := Walk.not_nil_of_ne (p := p) hne
  have hsnd := p.adj_snd hn
  by_cases hend : p.snd = y
  · have hed := p.mk_start_snd_mem_edges hn
    have hxy : G.Adj x y := hend ▸ hsnd
    obtain ⟨B,hB⟩ := exists_bridge_of_edge (M.image ⊤) hxy hoff
    rw [congrArg (fun t => s(x,t)) hend] at hed
    have hpEq := hp.eq_adj_toWalk_of_mem_edges hed
    have hsub : p.toSubgraph ≤ B.val := by
      rw [hpEq,Adj.toSubgraph_toWalk]
      refine ⟨fun z hz => hz.elim (fun e => e.symm ▸ hB.fst_mem) (fun e => e.symm ▸ hB.snd_mem),?_⟩
      intro a b he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hB
      · exact hB.symm
    exact ⟨B,label B hsub,hsub⟩
  · have hmem := List.mem_of_mem_tail (p.snd_mem_tail_support hn)
    have hoff' : p.snd ∉ (M.image ⊤).verts := fun h =>
      (hclean p.snd hmem h).elim hsnd.ne.symm hend
    obtain ⟨B,hB,_⟩ := existsUnique_bridge_of_off_vertex (M.image ⊤) hoff'
    have hsub := B.property.path_subset_of_internal p hmem hB hoff' hclean hp hxS hyS
    exact ⟨B,label B hsub,hsub⟩

/-- Subdivision preserves the induced edges on the vertices of a face. -/
theorem image_adj_of_induced {C : F.Subgraph}
    (hC : ∀ ⦃a b⦄, a ∈ C.verts → b ∈ C.verts → F.Adj a b → C.Adj a b)
    {x y : V} (hx : x ∈ (M.image C).verts) (hy : y ∈ (M.image C).verts)
    (hxy : (M.image ⊤).Adj x y) : (M.image C).Adj x y := by
  obtain ⟨a,b,e,hed⟩ := hxy
  have hab : C.Adj a b := by
    by_contra hno
    have end_x : x = M.branch a ∨ x = M.branch b := by
      by_contra! h
      exact hno (M.disk_adj_of_mem_interior e
        ((Walk.mem_verts_toSubgraph _).mp hed.fst_mem) h.1 h.2 hx)
    have end_y : y = M.branch a ∨ y = M.branch b := by
      by_contra! h
      exact hno (M.disk_adj_of_mem_interior e
        ((Walk.mem_verts_toSubgraph _).mp hed.snd_mem) h.1 h.2 hy)
    rcases end_x with rfl | rfl <;> rcases end_y with rfl | rfl
    · exact hed.ne rfl
    · exact hno (hC ((M.branch_mem_image_iff C a).mp hx) ((M.branch_mem_image_iff C b).mp hy) e)
    · exact hno (hC ((M.branch_mem_image_iff C a).mp hy) ((M.branch_mem_image_iff C b).mp hx) e)
    · exact hed.ne rfl
  exact ⟨a,b,hab,hed⟩

end Paper2.Surfaces.HegdeThomas.Subdivision

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

/-- A facial disk of a conforming expansion of a triangular disk system
contains every edge of the expansion between vertices of that face. -/
theorem expansion_disks_induced {A B : GraphWithDisks}
    (hA : A.disks = TriangularDisks A.graph) (h : Relation.ReflTransGen ConformingStep A B) :
    ∀ C ∈ B.disks, ∀ ⦃x y⦄, x ∈ C.verts → y ∈ C.verts → B.graph.Adj x y → C.Adj x y := by
  induction h with
  | refl =>
    intro C hC x y hx hy hed
    rw [hA] at hC
    rw [hC.1]
    exact ⟨hx,hy,hed⟩
  | tail _ hs ih =>
    obtain ⟨v,S,_,rfl⟩ := hs
    rintro _ ⟨C,hC,rfl⟩ x y hx hy hed
    by_cases he : x.getD v = y.getD v
    · cases x with
      | none =>
        cases y with
        | none => exact (hed.ne rfl).elim
        | some y =>
          change v = y at he
          subst y
          exact ((S.lift_first_mate C).mpr (S.crosses_of_both_lift_vertices C hx hy)).symm
      | some x =>
        cases y with
        | none =>
          change x = v at he
          subst x
          exact (S.lift_first_mate C).mpr (S.crosses_of_both_lift_vertices C hy hx)
        | some y => exact (hed.ne (congrArg some he)).elim
    · obtain ⟨hxy,hx',hy'⟩ := ExpansionProjection.descends_edge S hed he
      have hed' := S.lift_adj_of_adj C (ih C hC (S.lift_project_mem C hx) (S.lift_project_mem C hy) hxy)
      exact (congrArg₂ (S.lift C).Adj hx'.symm hy'.symm).mp hed'

end Paper2.Surfaces.HegdeThomas
