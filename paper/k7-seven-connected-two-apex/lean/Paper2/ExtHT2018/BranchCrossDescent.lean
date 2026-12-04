module

public import Paper2.ExtHT2018.CrossCorners
public import Paper2.ExtHT2018.CrossDescent
public import Paper2.ExtHT2018.FixedMeshTwins
public import Paper2.ExtHT2018.ProjectedCycle
public import Paper2.ExtHT2018.RetainedMarks

/-! Descent when two consecutive marked corners of a branch cross are
the two vertices of the last split. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {B : GraphWithDisks} {V : Type} {G : SimpleGraph V}

private theorem fixed_mesh_twin_of_last_split_cross
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ B)
    (hfree : ¬ HasK7Minor G) {v : B.Vertex} (S : Split B.graph v)
    (hconf : S.Conforming B.disks)
    {C : B.graph.Subgraph} (hC : C ∈ B.disks)
    {x y : B.Vertex} (hxv : x ≠ v) (hyv : y ≠ v) (hyx : y ≠ x)
    (hvC : some v ∈ (S.lift C).verts) (hyC : some y ∈ (S.lift C).verts)
    (hxC : (S.lift C).Adj none (some x))
    (hminor : IsMinor (addEdge (addEdge S.graph (some v) (some x)) none (some y)) G) :
    ∃ A : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A ∧
      Nat.card A.Vertex < Nat.card (Option B.Vertex) ∧
      ∃ w : A.Vertex, (A.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin A.graph w) G := by
  classical
  have hcross := S.crosses_of_both_lift_vertices C hxC.fst_mem hvC
  have hAlong : S.Along B.disks C := ⟨hconf,hC,hcross⟩
  obtain ⟨w,hw,_,_,hwC,_⟩ := hcross
  obtain ⟨u,hxu,hend⟩ := (S.lift_adj_at_unchanged C hxv none).mp hxC.symm
  have hu : u = v := (ExpansionProjection.projected_endpoint S u x).symm.trans
    (congrArg (fun z : Option B.Vertex => z.getD v) hend.symm)
  subst u
  have hx : x ∉ S.first := fun h => Option.some_ne_none _ ((S.endpoint_of_first h).symm.trans hend.symm)
  exact fixed_mesh_branch_cross_to_smaller_twin_of_next_contact hexp hfree S hAlong
    hxu.symm hwC hx hw (S.lift_project_mem C hyC) hyv hyx hminor

private theorem flip_cross_minor {U : Type} {F : SimpleGraph U} {v x y : U}
    (S : Split F v) (hx : x ≠ v) (hy : y ≠ v) :
    IsMinor (addEdge (addEdge S.flip.graph (some v) (some x)) none (some y))
      (addEdge (addEdge S.graph none (some x)) (some v) (some y)) := by
  classical
  let t := Equiv.swap (none : Option U) (some v)
  have tn : t none = some v := Equiv.swap_apply_left _ _
  have tv : t (some v) = none := Equiv.swap_apply_right _ _
  have stay {a : U} (h : a ≠ v) : t (some a) = some a :=
    Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none a) (fun e => h (Option.some.inj e))
  let f : addEdge (addEdge S.flip.graph (some v) (some x)) none (some y) →g
      addEdge (addEdge S.graph none (some x)) (some v) (some y) := ⟨t,fun {a b} h => by
    rcases h with (h | ⟨hne,⟨ha,hb⟩ | ⟨ha,hb⟩⟩) | ⟨hne,⟨ha,hb⟩ | ⟨ha,hb⟩⟩
    · exact Or.inl (Or.inl ((S.flip_adj_iff a b).mp h))
    · exact Or.inl (Or.inr ⟨t.injective.ne hne,Or.inl
        ⟨(congrArg t ha).trans tv,(congrArg t hb).trans (stay hx)⟩⟩)
    · exact Or.inl (Or.inr ⟨t.injective.ne hne,Or.inr
        ⟨(congrArg t ha).trans tv,(congrArg t hb).trans (stay hx)⟩⟩)
    · exact Or.inr ⟨t.injective.ne hne,Or.inl
        ⟨(congrArg t ha).trans tn,(congrArg t hb).trans (stay hy)⟩⟩
    · exact Or.inr ⟨t.injective.ne hne,Or.inr
        ⟨(congrArg t ha).trans tn,(congrArg t hb).trans (stay hy)⟩⟩⟩
  exact ⟨MinorModel.ofHom f t.injective⟩

end Paper2.Surfaces.KleinSquareMesh

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {B : GraphWithDisks} {V : Type} {G : SimpleGraph V}

/-- In a normalised branch cross, the final split mates have an
adjacent third foot. Move that contact across the split, then descend
to an expansion of smaller order. -/
theorem fixed_mesh_twin_of_normalised_branch_cross
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ B)
    (hfree : ¬ HasK7Minor G) {v : B.Vertex} (S : Split B.graph v)
    (hconf : S.Conforming B.disks)
    {C : B.graph.Subgraph} (hC : C ∈ B.disks)
    (P : ExpansionProjection (kleinMesh 4) S.graph) {C₀ : (kleinMesh 4).Subgraph}
    (hC₀ : C₀.verts.ncard ≤ 3) (hTrack : P.Tracks C₀ (S.lift C))
    {a b c d : Option B.Vertex} (hcyc : CyclicFour (S.lift C) a b c d)
    (hs : some v ∈ ({a,b,c,d} : Set (Option B.Vertex)))
    (hn : none ∈ ({a,b,c,d} : Set (Option B.Vertex)))
    (he : P.project (some v) = P.project none)
    (hsing : ∀ z ∈ (S.lift C).verts \ ({a,b,c,d} : Set (Option B.Vertex)),
      ∀ w, P.project w = P.project z → w = z)
    (hminor : IsMinor (addEdge (addEdge S.graph a c) b d) G) :
    ∃ A : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A ∧
      Nat.card A.Vertex < Nat.card (Option B.Vertex) ∧
      ∃ w : A.Vertex, (A.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin A.graph w) G := by
  classical
  obtain ⟨hfinite,hc⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  obtain ⟨hsub,hab,hac,had,hbc,hbd,hcd⟩ := hcyc.corner_facts
  have hK : 4 ≤ ({a,b,c,d} : Set (Option B.Vertex)).ncard := by
    rw [Set.ncard_insert_of_notMem (by simp [hab,hac,had]),
      Set.ncard_insert_of_notMem (by simp [hbc,hbd]),Set.ncard_pair hcd]
  have hsC := hsub hs
  have hnC := hsub hn
  have hAcross := S.crosses_of_both_lift_vertices C hnC hsC
  have hsn := (S.lift_first_mate C).mpr hAcross
  obtain ⟨z,hz,hAdj⟩ := hTrack.adjacent_mates_have_marked_neighbour
    (S.lift_isCircuit (hc C hC)) hC₀ hK hsub hsing hs hn hsn he
  obtain ⟨x,hz'⟩ : ∃ x : B.Vertex, z = some x := by
    cases z with
    | none => exact (hz.2 (Or.inr rfl)).elim
    | some z => exact ⟨z,rfl⟩
  subst z
  have hxv : x ≠ v := fun e => hz.2 (Or.inl (congrArg some e))
  rcases hAdj with hxs | hxn
  · obtain ⟨w,h',hdiag⟩ := hcyc.orient_adjacent_triple hn hs hz.1 hsn.symm hxs (Option.some_ne_none _).symm
    obtain ⟨hsub',_,_,hnw,_,hvw,hxw⟩ := h'.corner_facts
    obtain ⟨y,hy'⟩ : ∃ y : B.Vertex, w = some y := by
      cases w with
      | none => exact (hnw rfl).elim
      | some y => exact ⟨y,rfl⟩
    subst w
    have hyv : y ≠ v := fun e => hvw (congrArg some e.symm)
    have hyx : y ≠ x := fun e => hxw (congrArg some e.symm)
    have hyC : some y ∈ (S.lift C).verts := hsub' (Or.inr (Or.inr (Or.inr rfl)))
    have hs' : some v ∈ (S.flip.lift C).verts := (S.flip_lift_vert_iff C).mpr (by
      simpa only [Equiv.swap_apply_right] using hnC)
    have hy' : some y ∈ (S.flip.lift C).verts := (S.flip_lift_vert_iff C).mpr (by
      have he : Equiv.swap none (some v) (some y) = some y :=
        Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) (fun h => hyv (Option.some.inj h))
      rwa [he])
    have hx' : (S.flip.lift C).Adj none (some x) := (S.flip_lift_adj_iff C).mpr (by
      have he : Equiv.swap none (some v) (some x) = some x :=
        Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) (fun h => hxv (Option.some.inj h))
      rwa [Equiv.swap_apply_left,he])
    have hm : IsMinor (addEdge (addEdge S.graph none (some x)) (some v) (some y)) G := hdiag ▸ hminor
    exact fixed_mesh_twin_of_last_split_cross hexp hfree S.flip ((S.flip_conforming_iff _).mpr hconf)
      hC hxv hyv hyx hs' hy' hx' ((flip_cross_minor S hxv hyv).trans hm)
  · obtain ⟨w,h',hdiag⟩ := hcyc.orient_adjacent_triple hs hn hz.1 hsn hxn
      (fun e => hxv (Option.some.inj e.symm))
    obtain ⟨hsub',_,_,hvw,_,hnw,hxw⟩ := h'.corner_facts
    obtain ⟨y,hy'⟩ : ∃ y : B.Vertex, w = some y := by
      cases w with
      | none => exact (hnw rfl).elim
      | some y => exact ⟨y,rfl⟩
    subst w
    have hyv : y ≠ v := fun e => hvw (congrArg some e.symm)
    have hyx : y ≠ x := fun e => hxw (congrArg some e.symm)
    have hyC : some y ∈ (S.lift C).verts := hsub' (Or.inr (Or.inr (Or.inr rfl)))
    exact fixed_mesh_twin_of_last_split_cross hexp hfree S hconf hC hxv hyv hyx hsC hyC hxn
      (hdiag ▸ hminor)

end Paper2.Surfaces.KleinSquareMesh

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- A branch cross in a Klein expansion gives a cubic twin of strictly
smaller order. Retain just enough fibre cuts to keep the four feet
distinct before processing the last split. -/
theorem fixed_mesh_branch_cross_to_smaller_twin {V : Type} {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hfree : ¬ HasK7Minor G) (hCross : HasBranchCross A G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ B ∧
      Nat.card B.Vertex < Nat.card A.Vertex ∧
      ∃ w : B.Vertex, (B.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin B.graph w) G := by
  classical
  obtain ⟨C,hC,a,b,c,d,hcyc,hm⟩ := hCross
  obtain ⟨_,hab,_,had,hbc,_,hcd⟩ := hcyc.corner_facts
  let Base : GraphWithDisks := ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩
  let M : Set A.Vertex := {a,b,c,d}
  have haM : a ∈ M := Or.inl rfl
  have hbM : b ∈ M := Or.inr (Or.inl rfl)
  have hcM : c ∈ M := Or.inr (Or.inr (Or.inl rfl))
  have hdM : d ∈ M := Or.inr (Or.inr (Or.inr rfl))
  have apart {X : Type} {f : A.Vertex → X} (h : Set.InjOn f M)
      {a b : A.Vertex} (ha : a ∈ M) (hb : b ∈ M) (hn : a ≠ b) : f a ≠ f b :=
    fun e => hn (h ha hb e)
  obtain ⟨hc₀,hd₀,_,_⟩ := triangular_disks (j := 4) le_rfl
  obtain ⟨hfinite,hcircs⟩ := circuits_of_conforming_expansion hexp hc₀
  have hcov := (circuit_double_cover_of_expansion hexp hc₀ hd₀).2
  have hD := diskIntersections_of_expansion hexp triangular_diskIntersections
  obtain ⟨P₀,face₀,hT₀,hsurj,hTrack₀,_⟩ := exists_expansionProjection_disks hexp
    (fun C hC _ => (hc₀ C hC).incident)
  obtain ⟨C₀,hEq⟩ := hsurj ⟨C,hC⟩
  have hEq' : (face₀ C₀).val = C := congrArg Subtype.val hEq
  have hnot : ¬ Set.InjOn P₀.project M := by
    intro hi
    have h := P₀.cyclicFour_project_of_tracks (hc₀ C₀.val C₀.property) (hEq' ▸ hTrack₀ C₀) hcyc
      (apart hi haM hbM hab) (apart hi hbM hcM hbc) (apart hi hcM hdM hcd) (apart hi hdM haM had.symm)
    have h₁ := h.four_le_ncard
    have h₂ := C₀.property.2.1
    omega
  let P : MarkedProjection P₀ face₀ M Base := MarkedProjection.initial hT₀ hsurj hTrack₀
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun u => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) u)
  obtain ⟨D,R,v,S,hS,Q,hs,hn,he,hinj⟩ :=
    P.exists_refinement_with_last triangular_diskIntersections hD hc₀ hcircs hcov
      (finite_minDegree_of_expansion hexp hmin).2 hnot
  have hfiniteD := (circuits_of_conforming_expansion R.expansion hc₀).1
  obtain ⟨E,hE,hE'⟩ := (Q.backFace C₀).property
  have hFwdEq : (Q.forwardFace (Q.backFace C₀)).val = C :=
    (congrArg Subtype.val (Q.faceComp C₀)).trans hEq'
  have hFwd : Q.forward.Tracks (S.lift E) C := by
    rw [hE',← hFwdEq]
    exact Q.forwardTracks (Q.backFace C₀)
  have hBack : Q.back.Tracks C₀.val (S.lift E) := by
    rw [hE']
    exact Q.backTracks C₀
  have hEc : IsCircuit (S.lift E) :=
    S.lift_isCircuit ((circuits_of_conforming_expansion R.expansion hc₀).2 E hE)
  have hcyc' := Q.forward.cyclicFour_project_of_tracks hEc hFwd hcyc
    (apart hinj haM hbM hab) (apart hinj hbM hcM hbc) (apart hinj hcM hdM hcd)
    (apart hinj hdM haM had.symm)
  have hImg : Q.forward.project '' M =
      ({Q.forward.project a,Q.forward.project b,Q.forward.project c,Q.forward.project d} : Set (Option D.Vertex)) := by
    simp [M]
  have hsing (z : Option D.Vertex) (hz : z ∈ (S.lift E).verts \
      ({Q.forward.project a,Q.forward.project b,Q.forward.project c,Q.forward.project d} : Set (Option D.Vertex)))
      (w : Option D.Vertex) (hw : Q.back.project w = Q.back.project z) : w = z :=
    (Q.unrepresented z w hw.symm (fun h => hz.2 (hImg ▸ Q.marked z h))).symm
  have hM := (Q.forward.addEdge_addEdge_isMinor a b c d).trans hm
  obtain ⟨B,hB,hlt,hv⟩ := fixed_mesh_twin_of_normalised_branch_cross R.expansion hfree S hS hE Q.back
    C₀.property.2.1.le hBack hcyc' (hImg ▸ hs) (hImg ▸ hn) he hsing hM
  exact ⟨B,hB,hlt.trans_le (minor_card_le Q.forward.toMinorModel),hv⟩

end Paper2.Surfaces.KleinSquareMesh

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- Every branch cross in a conforming Klein expansion forces a
complete minor of order seven in a weakly four-connected host. -/
theorem fixed_mesh_K7_of_branch_cross {V : Type} [Finite V] {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hG : WeaklyFourConnected G) (hCross : HasBranchCross A G) : HasK7Minor G := by
  classical
  by_contra hfree
  let Base : GraphWithDisks := ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩
  let Feasible (n : ℕ) := ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep Base B ∧
    Nat.card B.Vertex = n ∧ HasBranchCross B G
  have hex : ∃ n, Feasible n := ⟨_,A,hexp,rfl,hCross⟩
  obtain ⟨B,hB,hn,hCross⟩ := Nat.find_spec hex
  obtain ⟨D,hD,hDlt,v,hvd,hTwin⟩ := fixed_mesh_branch_cross_to_smaller_twin hB hfree hCross
  obtain ⟨E,hE,hEle,hCross'⟩ := fixed_mesh_branch_cross_of_twin hD hG hfree hvd hTwin
  have hm := Nat.find_min' hex (show Feasible (Nat.card E.Vertex) from ⟨E,hE,rfl,hCross'⟩)
  exact (not_lt_of_ge hm) (hn ▸ hEle.trans_lt hDlt)

end Paper2.Surfaces.KleinSquareMesh
