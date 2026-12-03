module

public import Paper2.ExtHT2018.TripodEscape
public import Paper2.ExtHT2018.RigidBridges
public import Paper2.ExtHT2018.SaturatedTriangles
public import Paper2.ExtHT2018.SubdividedCircuits

/-! The four attachments supplied by a tripod and its escape lie on
one lifted face. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision.Tripod

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
  {M : Subdivision F G} (P : Tripod M)

private theorem support_subset_bridge {S B : G.Subgraph} (hB : IsBridge S B)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (ha : a ∈ B.verts)
    (hClean : ∀ z ∈ p.support, z ∈ S.verts → z = b) :
    ∀ z ∈ p.support, z ∈ B.verts := by
  induction p with
  | @nil a =>
    intro z hz
    have he : z = a := by simpa using hz
    exact he.symm ▸ ha
  | @cons a u b h p ih =>
    have hne : a ≠ b := fun he => ((Walk.cons_isPath_iff h p).mp hp).2 (he.symm ▸ p.end_mem_support)
    have haOff : a ∉ S.verts := fun hS => hne (hClean a (Walk.cons h p).start_mem_support hS)
    have hu := (hB.adj_of_off_vertex ha haOff h).snd_mem
    intro z hz
    rw [Walk.support_cons,List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih hp.of_cons hu (fun t ht => hClean t (List.mem_cons.mpr (Or.inr ht))) z hz

/-- All four contacts of the outer arms, the third leg and the escape
belong to a single bridge of the current subdivision. -/
theorem exists_bridge_of_escape {x y : V}
    (hOuter : x ∈ P.outer) (hy : y ∈ (M.image ⊤).verts)
    (r : G.Walk x y) (hr : r.IsPath)
    (hrS : ∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = y) :
    ∃ B : {B : G.Subgraph // IsBridge (M.image ⊤) B},
      ({P.x₁,P.y₁,P.y₂,y} : Set V) ⊆ B.val.verts ∩ (M.image ⊤).verts := by
  let s := P.sideLeft.append P.sideRight
  let c := P.centre.append P.tail
  have hx₃ : P.x₃ ∈ s.support := (Walk.mem_support_append_iff _ _).mpr
    (Or.inl P.sideLeft.end_mem_support)
  have hx₃S : P.x₃ ∉ (M.image ⊤).verts := by
    intro h
    have he := P.link_meets P.x₃ P.link.start_mem_support h
    exact List.disjoint_left.mp P.side_centre_disjoint hx₃ (he.symm ▸ c.end_mem_support)
  obtain ⟨B,hx₃B,_⟩ := existsUnique_bridge_of_off_vertex (M.image ⊤) hx₃S
  have hx₁ : P.x₁ ∈ (M.image ⊤).verts :=
    Or.inr ⟨P.a,P.b,P.edge,P.middle_mem_segment (Or.inl P.middleLeft.start_mem_support)⟩
  have hx₂ : P.x₂ ∈ (M.image ⊤).verts :=
    Or.inr ⟨P.a,P.b,P.edge,P.middle_mem_segment (Or.inl P.middleLeft.end_mem_support)⟩
  have hy₁ : P.y₁ ∈ (M.image ⊤).verts :=
    Or.inr ⟨P.a,P.b,P.edge,P.middle_mem_segment (Or.inr P.middleRight.end_mem_support)⟩
  have hx₂y₃ : P.x₂ ≠ P.y₃ := by
    intro he
    have he' := P.link_meets _ P.link.end_mem_support (he ▸ hx₂)
    exact P.outside_segment (he' ▸ he ▸ P.middle_mem_segment (Or.inl P.middleLeft.end_mem_support))
  have hsB : s.toSubgraph ≤ B.val :=
    B.property.path_subset_of_internal s hx₃ hx₃B hx₃S P.side_meets P.side_path hx₁ hy₁
  have hlB := support_subset_bridge B.property P.link P.link_path hx₃B
    (fun z hz hzS => P.link_centre z hz
      ((P.link_meets z hz hzS).symm ▸ c.end_mem_support))
  have hTail : ∀ z ∈ P.tail.support, z ∈ (M.image ⊤).verts → z = P.y₂ := by
    intro z hz hzS
    have he := P.centre_meets z ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz)) hzS
    exact he.resolve_left (fun h => P.centre_path.ne_of_mem_support_of_append hx₂y₃
      P.centre.start_mem_support (h ▸ hz) rfl)
  have hy₂B := support_subset_bridge B.property P.tail P.centre_path.of_append_right
    (hlB P.y₃ P.link.end_mem_support) hTail P.y₂ P.tail.end_mem_support
  have hxB : x ∈ B.val.verts := hOuter.elim
    (fun h => hsB.1 ((Walk.mem_verts_toSubgraph _).mpr h)) (hlB x)
  have hyB := support_subset_bridge B.property r hr hxB hrS y r.end_mem_support
  refine ⟨B,?_⟩
  rintro z (rfl | rfl | rfl | rfl)
  · exact ⟨hsB.1 ((Walk.mem_verts_toSubgraph s).mpr s.start_mem_support),hx₁⟩
  · exact ⟨hsB.1 ((Walk.mem_verts_toSubgraph s).mpr s.end_mem_support),hy₁⟩
  · exact ⟨hy₂B,P.outside⟩
  · exact ⟨hyB,hy⟩

theorem first_feet_ne : P.x₁ ≠ P.y₁ := by
  have hs := M.isPath P.edge
  rw [← P.segment_eq] at hs
  have hpath : (P.left.append (P.middleLeft.append P.middleRight)).IsPath := by
    rw [Walk.append_assoc]
    exact hs.of_append_left
  exact hpath.of_append_right.ne_of_mem_support_of_append P.hx₂y₁.symm
    P.middleLeft.start_mem_support P.middleRight.end_mem_support

/-- A facial circuit containing the first two feet of a tripod contains
its underlying segment when the base face is induced. -/
theorem segment_adj_of_feet {C : F.Subgraph}
    (hC : ∀ ⦃a b : U⦄, a ∈ C.verts → b ∈ C.verts → F.Adj a b → C.Adj a b)
    (hx : P.x₁ ∈ (M.image C).verts) (hy : P.y₁ ∈ (M.image C).verts) :
    C.Adj P.a P.b := by
  have hxSeg := P.middle_mem_segment (Or.inl P.middleLeft.start_mem_support)
  have hySeg := P.middle_mem_segment (Or.inr P.middleRight.end_mem_support)
  have hs := M.isPath P.edge
  rw [← P.segment_eq] at hs
  have hpath : (P.left.append (P.middleLeft.append P.middleRight)).IsPath := by
    rw [Walk.append_assoc]
    exact hs.of_append_left
  have hxy := P.first_feet_ne
  have hxLast : P.x₁ ≠ M.branch P.b := by
    intro he
    exact hs.ne_of_mem_support_of_append hxy
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl
        ((Walk.mem_support_append_iff _ _).mpr (Or.inl P.left.end_mem_support))))
      (he.symm ▸ P.right.end_mem_support) rfl
  have hyFirst : P.y₁ ≠ M.branch P.a := by
    intro he
    exact hpath.ne_of_mem_support_of_append hxy.symm P.left.start_mem_support
      ((Walk.mem_support_append_iff _ _).mpr (Or.inr P.middleRight.end_mem_support)) he.symm
  by_cases hxFirst : P.x₁ = M.branch P.a
  · by_cases hyLast : P.y₁ = M.branch P.b
    · exact hC ((M.branch_mem_image_iff _ _).mp (hxFirst ▸ hx))
        ((M.branch_mem_image_iff _ _).mp (hyLast ▸ hy)) P.edge
    · exact M.disk_adj_of_mem_interior P.edge hySeg hyFirst hyLast hy
  · exact M.disk_adj_of_mem_interior P.edge hxSeg hxFirst hxLast hx

end Paper2.Surfaces.HegdeThomas.Subdivision.Tripod
