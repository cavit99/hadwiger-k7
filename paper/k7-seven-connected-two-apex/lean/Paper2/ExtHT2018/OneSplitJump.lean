module

public import Paper2.ExtHT2018.ExpansionProjection

/-! Descending a nonconfluent added edge through a single conforming split. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

theorem addEdge_comm (F : SimpleGraph U) (a b : U) : addEdge F a b = addEdge F b a := by
  ext x y
  simp [addEdge,SimpleGraph.fromRel,or_comm,and_comm]

theorem addEdge_minor_ofHom (f : F →g H) (hf : Function.Injective f) (a b : U) :
    IsMinor (addEdge F a b) (addEdge H (f a) (f b)) := by
  let g : addEdge F a b →g addEdge H (f a) (f b) := ⟨f,fun {_ _} h => by
    rcases h with he | ⟨hn,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl (f.map_adj he)
    · exact Or.inr ⟨hf.ne hn,Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨hf.ne hn,Or.inr ⟨rfl,rfl⟩⟩⟩
  exact ⟨MinorModel.ofHom g hf⟩

namespace Split

variable {v : U} (S : Split F v)

theorem edge_covered_of_conforming {D : Disks F}
    (hD : ∀ ⦃a b⦄, F.Adj a b → ∃ C ∈ D, C.Adj a b) (hS : S.Conforming D)
    {x y : Option U} (h : S.graph.Adj x y) :
    ∃ C ∈ S.disks D, C.Adj x y := by
  rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_,⟨a,b,h,rfl,rfl⟩ | ⟨a,b,h,rfl,rfl⟩⟩
  · exact h.elim
  · obtain ⟨C,hC,_,_,_,hcross,_,_,_⟩ := hS
    exact ⟨S.lift C,⟨C,hC,rfl⟩,(S.lift_first_mate C).mpr hcross⟩
  · obtain ⟨C,hC,_,_,_,hcross,_,_,_⟩ := hS
    exact ⟨S.lift C,⟨C,hC,rfl⟩,((S.lift_first_mate C).mpr hcross).symm⟩
  · obtain ⟨C,hC,h⟩ := hD h
    exact ⟨S.lift C,⟨C,hC,rfl⟩,S.lift_adj_of_adj C h⟩
  · obtain ⟨C,hC,h⟩ := hD h.symm
    exact ⟨S.lift C,⟨C,hC,rfl⟩,S.lift_adj_of_adj C h⟩

/-- Moving one contact from the first copy to the second copy of the
split vertex. -/
def moveContact [Finite U] (w : U) (hcard : 2 ≤ (S.first \ {w}).ncard) : Split F v where
  first := S.first \ {w}
  subset := fun _ h => S.subset h.1
  first_size := hcard
  second_size := S.second_size.trans (Set.ncard_le_ncard (fun _ h => ⟨h.1,fun h' => h.2 h'.1⟩))

private theorem move_endpoint [Finite U] {w : U} (hcard : 2 ≤ (S.first \ {w}).ncard)
    {a b : U} (h : s(a,b) ≠ s(v,w)) :
    (S.moveContact w hcard).endpoint a b = S.endpoint a b := by
  classical
  by_cases he : a = v
  · subst a
    have hb : b ≠ w := fun e => h (congrArg (fun t => s(v,t)) e)
    simp [Split.endpoint,moveContact,hb]
  · rw [(S.moveContact w hcard).endpoint_of_ne he,S.endpoint_of_ne he]

theorem moveContact_isMinor [Finite U] {w : U} (hw : w ≠ v) (hcard : 2 ≤ (S.first \ {w}).ncard) :
    IsMinor (S.moveContact w hcard).graph (addEdge S.graph none (some w)) := by
  let T := S.moveContact w hcard
  have old {a b : U} (h : F.Adj a b) : (addEdge S.graph none (some w)).Adj
      (T.endpoint a b) (T.endpoint b a) := by
    by_cases he : s(a,b) = s(v,w)
    · have h₁ : T.endpoint v w = none := by
        classical
        exact ite_eq_left ⟨rfl,fun h => h.2 rfl⟩
      have h₂ := T.endpoint_of_ne (y := v) hw
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rw [h₁,h₂]
      · exact Or.inr ⟨fun h => Option.some_ne_none _ h.symm,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inr ⟨Option.some_ne_none _,Or.inr ⟨rfl,rfl⟩⟩
    · rw [S.move_endpoint hcard he,S.move_endpoint hcard (fun h => he (Sym2.eq_swap.trans h))]
      exact Or.inl (S.adj_endpoint h)
  let f : T.graph →g addEdge S.graph none (some w) := ⟨id,fun {_ _} h => by
    rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_,⟨a,b,h,rfl,rfl⟩ | ⟨a,b,h,rfl,rfl⟩⟩
    · exact h.elim
    · exact Or.inl S.first_mate_adj
    · exact Or.inl S.first_mate_adj.symm
    · exact old h
    · exact (old h).symm⟩
  exact ⟨MinorModel.ofHom f Function.injective_id⟩

theorem crosses_moveContact [Finite U] {w : U} (hcard : 2 ≤ (S.first \ {w}).ncard)
    {C : F.Subgraph} (hw : ¬ C.Adj v w) (hC : S.Crosses C) : (S.moveContact w hcard).Crosses C := by
  obtain ⟨x,hx,y,hy,hxa,hya⟩ := hC
  exact ⟨x,⟨hx,fun h => hw (h ▸ hxa)⟩,y,fun h => hy h.1,hxa,hya⟩

end Split

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

private theorem face_for_mesh_edge ⦃a b : Vertex 4⦄ (hab : (kleinMesh 4).Adj a b) :
    ∃ C ∈ TriangularDisks (kleinMesh 4), C.Adj a b := by
  classical
  obtain ⟨C,hC,hv,he⟩ := clique_in_triangular_disk le_rfl ({a,b} : Set _)
    (by
      rintro u (rfl | rfl) v (rfl | rfl) hn
      · exact (hn rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hn rfl).elim)
  exact ⟨C,hC,he a (Or.inl rfl) b (Or.inr rfl) hab⟩

private theorem moveContact_across_missing_face
    {v w : Vertex 4} (S : Split (kleinMesh 4) v) (h : w ∈ S.first)
    (hS : S.Conforming (TriangularDisks (kleinMesh 4)))
    (hjump : ¬ Confluent (S.disks (TriangularDisks (kleinMesh 4))) none (some w)) :
    HasK7Minor (addEdge S.graph none (some w)) := by
  classical
  have hwv : (kleinMesh 4).Adj v w := S.subset h
  let D := TriangularDisks (kleinMesh 4)
  have hOn {C : (kleinMesh 4).Subgraph} (hC : C ∈ D) (hw : C.Adj v w) :
      ∀ z, C.Adj v z → z ∈ S.first := by
    have hW := ((S.lift_first_adj C w).mpr ⟨hw,h⟩).snd_mem
    intro z hz
    by_contra hn
    have he : S.endpoint v z = none := ite_eq_left ⟨rfl,hn⟩
    have hx : none ∈ (S.lift C).verts := ⟨(v,z),hz,he⟩
    exact hjump ⟨S.lift C,⟨C,hC,rfl⟩,hx,hW⟩
  have hcount := (triangular_disks (j := 4) le_rfl).2.1 s(v,w) hwv
  obtain ⟨P,Q,hPQ,hSet⟩ := Set.ncard_eq_two.mp hcount
  have hPM : P ∈ D ∧ P.Adj v w := by
    change P ∈ {C | C ∈ D ∧ s(v,w) ∈ C.edgeSet}
    rw [hSet]
    exact Or.inl rfl
  have hQM : Q ∈ D ∧ Q.Adj v w := by
    change Q ∈ {C | C ∈ D ∧ s(v,w) ∈ C.edgeSet}
    rw [hSet]
    exact Or.inr rfl
  obtain ⟨a,hva,hwa,hP⟩ := triangle_disk_with_edge hPM.1 hPM.2
  obtain ⟨b,hvb,hwb,hQ⟩ := triangle_disk_with_edge hQM.1 hQM.2
  have hab : a ≠ b := by
    intro h
    exact hPQ (hP.trans (h ▸ hQ.symm))
  have ha : P.Adj v a := by
    have hv : v ∈ P.verts := hPM.2.fst_mem
    have ha : a ∈ P.verts := hP.symm ▸ (show a ∈ ({v,w,a} : Set _) from Or.inr (Or.inr rfl))
    rw [hP]
    exact ⟨Or.inl rfl,Or.inr (Or.inr rfl),hPM.1.2.2 hv ha hva⟩
  have hb : Q.Adj v b := by
    have hV : v ∈ Q.verts := hQM.2.fst_mem
    have hB : b ∈ Q.verts := hQ.symm ▸ (show b ∈ ({v,w,b} : Set _) from Or.inr (Or.inr rfl))
    rw [hQ]
    exact ⟨Or.inl rfl,Or.inr (Or.inr rfl),hQM.1.2.2 hV hB hvb⟩
  have hc : 2 ≤ (S.first \ {w}).ncard := by
    have hsub : ({a,b} : Set (Vertex 4)) ⊆ S.first \ {w} := by
      rintro z (hz | hz)
      · exact hz.symm ▸ ⟨hOn hPM.1 hPM.2 a ha,hwa.symm⟩
      · exact hz.symm ▸ ⟨hOn hQM.1 hQM.2 b hb,hwb.symm⟩
    exact (Set.ncard_pair hab).ge.trans (Set.ncard_le_ncard hsub)
  let T := S.moveContact w hc
  have hTP : T.Crosses P := ⟨a,⟨hOn hPM.1 hPM.2 a ha,hwa.symm⟩,w,fun h => h.2 rfl,ha,hPM.2⟩
  have hUncross {C : (kleinMesh 4).Subgraph} (hC : C ∈ D) (hCross : S.Crosses C) :
      ¬ C.Adj v w := by
    intro h
    obtain ⟨x,_,y,hy,_,hy'⟩ := hCross
    exact hy (hOn hC h y hy')
  obtain ⟨A,hA,B,hB,hAB,hSA,hSB,_,_⟩ := hS
  have hAw := hUncross hA hSA
  have hBw := hUncross hB hSB
  have hTA := S.crosses_moveContact hc hAw hSA
  have hTB := S.crosses_moveContact hc hBw hSB
  have hT : ¬ T.Conforming D := by
    rintro ⟨C,_,E,_,_,_,_,honly,_⟩
    have hAP : A ≠ P := fun h => hAw (h.symm ▸ hPM.2)
    have hBP : B ≠ P := fun h => hBw (h.symm ▸ hPM.2)
    have h₁ := honly A hA hTA
    have h₂ := honly B hB hTB
    have h₃ := honly P hPM.1 hTP
    grind
  exact (fixed_mesh_enlargement_hasK7Minor (.split v T hT)).trans (S.moveContact_isMinor hwv.ne.symm hc)

/-- An added edge from the second split vertex to an old vertex that
shares no lifted face with it yields a complete minor of order seven. -/
theorem fixed_mesh_K7_of_jump_from_split_mate {v w : Vertex 4}
    (S : Split (kleinMesh 4) v) (hw : w ≠ v)
    (hS : S.Conforming (TriangularDisks (kleinMesh 4)))
    (hjump : ¬ Confluent (S.disks (TriangularDisks (kleinMesh 4))) none (some w)) :
    HasK7Minor (addEdge S.graph none (some w)) := by
  by_cases hva : (kleinMesh 4).Adj v w
  · by_cases hFirst : w ∈ S.first
    · exact moveContact_across_missing_face S hFirst hS hjump
    · have he := S.second_edge hva hFirst
      obtain ⟨C,hC,hAdj⟩ := S.edge_covered_of_conforming face_for_mesh_edge hS he
      exact (hjump ⟨C,hC,hAdj.fst_mem,hAdj.snd_mem⟩).elim
  · exact (fixed_mesh_jump_hasK7Minor v w hw.symm hva).trans
      ((ExpansionProjection.ofSplit S).addEdge_isMinor none (some w))

private theorem fixed_mesh_K7_of_jump_from_retained {v w : Vertex 4}
    (S : Split (kleinMesh 4) v) (hw : w ≠ v)
    (hS : S.Conforming (TriangularDisks (kleinMesh 4)))
    (hjump : ¬ Confluent (S.disks (TriangularDisks (kleinMesh 4))) (some v) (some w)) :
    HasK7Minor (addEdge S.graph (some v) (some w)) := by
  classical
  let e := Equiv.swap (none : Option (Vertex 4)) (some v)
  have hv : e none = some v := Equiv.swap_apply_left _ _
  have hW : e (some w) = some w := Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _)
    (fun h => hw (Option.some.inj h))
  have hj : ¬ Confluent (S.flip.disks (TriangularDisks (kleinMesh 4))) none (some w) := by
    rintro ⟨_,⟨C,hC,rfl⟩,ha,hb⟩
    have ha' := (S.flip_lift_vert_iff C).mp ha
    have hb' := (S.flip_lift_vert_iff C).mp hb
    exact hjump ⟨S.lift C,⟨C,hC,rfl⟩,hv ▸ ha',hW ▸ hb'⟩
  have hMinor := addEdge_minor_ofHom S.flipHom e.injective none (some w)
  change IsMinor (addEdge S.flip.graph none (some w)) (addEdge S.graph (e none) (e (some w))) at hMinor
  rw [hv,hW] at hMinor
  exact (fixed_mesh_K7_of_jump_from_split_mate S.flip hw ((S.flip_conforming_iff _).mpr hS) hj).trans hMinor

/-- A nonconfluent added edge on a one-step conforming expansion has
a complete minor of order seven, for every choice of its endpoints. -/
theorem fixed_mesh_K7_of_one_split_jump {v : Vertex 4}
    (S : Split (kleinMesh 4) v) (hS : S.Conforming (TriangularDisks (kleinMesh 4)))
    {x y : Option (Vertex 4)} (hne : x ≠ y)
    (hjump : ¬ Confluent (S.disks (TriangularDisks (kleinMesh 4))) x y) :
    HasK7Minor (addEdge S.graph x y) := by
  have hn : ¬ S.graph.Adj x y := by
    intro h
    obtain ⟨C,hC,hAdj⟩ := S.edge_covered_of_conforming face_for_mesh_edge hS h
    exact hjump ⟨C,hC,hAdj.fst_mem,hAdj.snd_mem⟩
  have reverse_jmp : ¬ Confluent (S.disks (TriangularDisks (kleinMesh 4))) y x := by
    rintro ⟨C,hC,hy,hx⟩
    exact hjump ⟨C,hC,hx,hy⟩
  cases x with
  | none =>
    cases y with
    | none => exact (hne rfl).elim
    | some w =>
      by_cases h : w = v
      · subst w
        exact (hn S.first_mate_adj.symm).elim
      · exact fixed_mesh_K7_of_jump_from_split_mate S h hS hjump
  | some u =>
    cases y with
    | none =>
      by_cases h : u = v
      · subst u
        exact (hn S.first_mate_adj).elim
      · rw [addEdge_comm]
        exact fixed_mesh_K7_of_jump_from_split_mate S h hS reverse_jmp
    | some w =>
      by_cases hu : u = v
      · subst u
        exact fixed_mesh_K7_of_jump_from_retained S (fun h => hne (congrArg some h.symm)) hS hjump
      · by_cases hw : w = v
        · subst w
          rw [addEdge_comm]
          exact fixed_mesh_K7_of_jump_from_retained S hu hS reverse_jmp
        · have hn' : ¬ (kleinMesh 4).Adj u w := by
            intro h
            apply hn
            simpa only [S.endpoint_of_ne hu,S.endpoint_of_ne hw] using S.adj_endpoint h
          exact (fixed_mesh_jump_hasK7Minor u w (fun h => hne (congrArg some h)) hn').trans
            ((ExpansionProjection.ofSplit S).addEdge_isMinor (some u) (some w))

end Paper2.Surfaces.KleinSquareMesh
