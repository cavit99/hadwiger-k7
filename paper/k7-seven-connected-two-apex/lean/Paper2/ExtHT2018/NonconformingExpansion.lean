module

public import Paper2.ExtHT2018.NestedSplit
public import Paper2.ExtHT2018.KleinJump

/-! Descend nonconforming splits through a conforming expansion. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

namespace Split

variable {U : Type} [Finite U] {F : SimpleGraph U} {v : U}
variable (S : Split F v) {D : Disks F}

/-- A nonconforming split descends through one conforming split. -/
theorem exists_descent_of_nonconforming {w : Option U} (T : Split S.graph w)
    (hD : (diskLink D v).Connected) (hS : S.Conforming D) (hT : ¬ T.Conforming (S.disks D)) :
    ∃ (x : U) (R : Split F x), ¬ R.Conforming D ∧ IsMinor R.graph T.graph := by
  have retained (A : Split F v) (T : Split A.graph (some v))
      (hA : A.Conforming D) (hT : ¬ T.Conforming (A.disks D)) :
      ∃ R : Split F v, ¬ R.Conforming D ∧ IsMinor R.graph T.graph := by
    by_cases hm : none ∈ T.first
    · have hm' : none ∉ T.flip.first := fun h => h.2 hm
      let R := A.nestedPullback T.flip hm'
      exact ⟨R, fun h => hT ((T.flip_conforming_iff _).mp (A.conforming_of_nestedPullback T.flip hm' hD hA h)),
        (A.nestedPullback_isMinor T.flip hm').trans T.flip_isMinor⟩
    · exact ⟨A.nestedPullback T hm, fun h => hT (A.conforming_of_nestedPullback T hm hD hA h),
        A.nestedPullback_isMinor T hm⟩
  cases w with
  | none =>
    let R := S.atFlippedFirst T
    have hR : ¬ R.Conforming (S.flip.disks D) := fun h => hT (S.conforming_of_atFlippedFirst T h)
    obtain ⟨U,hU,hminor⟩ := retained S.flip R ((S.flip_conforming_iff D).mpr hS) hR
    exact ⟨v,U,hU,hminor.trans (S.atFlippedFirst_isMinor T)⟩
  | some w =>
    by_cases he : w = v
    · subst w
      obtain ⟨R,hR,hminor⟩ := retained S T hS hT
      exact ⟨v,R,hR,hminor⟩
    · exact ⟨w,S.pullbackOther he T,fun h => hT (S.conforming_of_pullbackOther he T h),
        S.pullbackOther_isMinor he T⟩

end Split

/-- The host contains a split minor that is nonconforming for the given disks. -/
def HasNonconformingSplitMinor (A : GraphWithDisks) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (x : A.Vertex) (S : Split A.graph x), ¬ S.Conforming A.disks ∧ IsMinor S.graph G

/-- Iterating split descent through the conforming expansion preserves a
nonconforming split minor and its host. -/
theorem nonconformingSplitMinor_descends {A B : GraphWithDisks} [Finite A.Vertex]
    (hAB : Relation.ReflTransGen ConformingStep A B) (hA : ∀ v, (diskLink A.disks v).Connected)
    {V : Type} {G : SimpleGraph V} (hB : HasNonconformingSplitMinor B G) :
    HasNonconformingSplitMinor A G := by
  have induct : Finite B.Vertex ∧ (∀ v, (diskLink B.disks v).Connected) ∧
      (HasNonconformingSplitMinor B G → HasNonconformingSplitMinor A G) := by
    clear hB
    induction hAB with
    | refl => exact ⟨inferInstance, hA, fun h => h⟩
    | @tail M N _ hMN ih =>
      obtain ⟨v,S,hS,rfl⟩ := hMN
      have : Finite M.Vertex := ih.1
      refine ⟨inferInstanceAs (Finite (Option M.Vertex)), S.connected_diskLinks_of_split ih.2.1, ?_⟩
      rintro ⟨w,T,hT,hMinor⟩
      obtain ⟨x,R,hR,hRT⟩ := S.exists_descent_of_nonconforming T (ih.2.1 v) hS hT
      exact ih.2.2 ⟨x,R,hR,hRT.trans hMinor⟩
  exact induct.2.2 hB

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- The six-cycle neighbourhoods of the fixed Klein mesh are also its
links in the triangular facial disk system. -/
theorem fixed_mesh_connected_diskLinks (v : Vertex 4) :
    (diskLink (TriangularDisks (kleinMesh 4)) v).Connected := by
  obtain ⟨q,hq⟩ := chordless_six_links (j := 4) le_rfl v
  have next (i : Fin 6) : (diskLink (TriangularDisks (kleinMesh 4)) v).Adj (q i) (q (i+1)) := by
    let a := (q i).val
    let b := (q (i+1)).val
    have ha : (kleinMesh 4).Adj v a := (q i).property
    have hb : (kleinMesh 4).Adj v b := (q (i+1)).property
    have hab : (kleinMesh 4).Adj a b := (hq _ _).mpr (Or.inl rfl)
    let C := inducedSubgraph (kleinMesh 4) {v,a,b}
    refine ⟨fun h => hab.ne (congrArg Subtype.val h),C,triangle_on ha hab hb.symm,?_⟩
    intro z
    constructor
    · intro hz
      rcases hz.snd_mem with he | he | he
      · exact ((C.adj_sub hz).ne he.symm).elim
      · exact Or.inl he
      · exact Or.inr he
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl,Or.inr (Or.inl rfl),ha⟩
      · exact ⟨Or.inl rfl,Or.inr (Or.inr rfl),hb⟩
  have hreach (i : Fin 6) : (diskLink (TriangularDisks (kleinMesh 4)) v).Reachable (q 0) (q i) := by
    fin_cases i
    · exact Reachable.rfl
    · exact (next 0).reachable
    · exact (next 0).reachable.trans (next 1).reachable
    · exact ((next 0).reachable.trans (next 1).reachable).trans (next 2).reachable
    · exact (((next 0).reachable.trans (next 1).reachable).trans (next 2).reachable).trans (next 3).reachable
    · exact (next 5).symm.reachable
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨q 0⟩⟩
  have h := (hreach (q.symm a)).symm.trans (hreach (q.symm b))
  rwa [q.apply_symm_apply, q.apply_symm_apply] at h

/-- A fixed-mesh minor in a host with no complete minor of order seven
has a conforming expansion with a subdivision and no further split minor. -/
theorem fixed_mesh_maximal_conforming_subdivision {V : Type} [Finite V] {G : SimpleGraph V}
    (hfree : ¬ HasK7Minor G) (hminor : IsMinor (kleinMesh 4) G) :
    ∃ A : GraphWithDisks,
      Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A ∧
      Nonempty (Subdivision A.graph G) ∧
      ∀ (v : A.Vertex) (S : Split A.graph v), ¬ IsMinor S.graph G := by
  classical
  let A : GraphWithDisks := ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩
  have : Finite A.Vertex := inferInstanceAs (Finite (Vertex 4))
  let Feasible (n : ℕ) := ∃ B : GraphWithDisks, Finite B.Vertex ∧
    Relation.ReflTransGen ConformingStep A B ∧ IsMinor B.graph G ∧
    Nat.card V - Nat.card B.Vertex = n
  have hex : ∃ n, Feasible n :=
    ⟨_, A, inferInstanceAs (Finite (Vertex 4)), .refl, hminor, rfl⟩
  obtain ⟨B,hfin,hAB,hB,hn⟩ := Nat.find_spec hex
  let _ : Finite B.Vertex := hfin
  have hs (v : B.Vertex) (S : Split B.graph v) : ¬ IsMinor S.graph G := by
    intro hMinor
    by_cases hS : S.Conforming B.disks
    · let C : GraphWithDisks := ⟨Option B.Vertex, S.graph, S.disks B.disks⟩
      have hCfin : Finite C.Vertex := inferInstanceAs (Finite (Option B.Vertex))
      have hPlus : Nat.card C.Vertex = Nat.card B.Vertex + 1 := by
        change Nat.card (Option B.Vertex) = Nat.card B.Vertex + 1
        let _ := Fintype.ofFinite B.Vertex
        simp [Nat.card_eq_fintype_card]
      obtain ⟨N⟩ := hMinor
      have hcard : Nat.card C.Vertex ≤ Nat.card V := minor_card_le N
      have hMin := Nat.find_min' hex (show Feasible (Nat.card V - Nat.card C.Vertex)
        from ⟨C,hCfin,.tail hAB ⟨v,S,hS,rfl⟩,⟨N⟩,rfl⟩)
      omega
    · obtain ⟨w,R,hR,hRM⟩ := nonconformingSplitMinor_descends hAB fixed_mesh_connected_diskLinks
        ⟨v,S,hS,hMinor⟩
      exact hfree ((fixed_mesh_enlargement_hasK7Minor (.split w R hR)).trans hRM)
  obtain ⟨N⟩ := hB
  have hsub := (subdivision_or_split_minor N).resolve_right
    (fun ⟨v,S,h⟩ => hs v S h)
  exact ⟨B,hAB,hsub,hs⟩

/-- Refine a fixed-mesh minor to a conforming subdivision in a host with
no complete minor of order seven. -/
theorem fixed_mesh_conforming_subdivision_of_minor {V : Type} [Finite V] {G : SimpleGraph V}
    (hfree : ¬ HasK7Minor G) (hminor : IsMinor (kleinMesh 4) G) :
    ∃ A : GraphWithDisks,
      Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A ∧
      Nonempty (Subdivision A.graph G) := by
  obtain ⟨A,hA,hsub,_⟩ := fixed_mesh_maximal_conforming_subdivision hfree hminor
  exact ⟨A,hA,hsub⟩

/-- Every nonconforming split immediately after a conforming split of the
fixed mesh gives a complete minor of order seven. -/
theorem hasK7Minor_of_one_step_nonconforming
    {v : Vertex 4} (S : Split (kleinMesh 4) v) {w : Option (Vertex 4)} (T : Split S.graph w)
    (hS : S.Conforming (TriangularDisks (kleinMesh 4)))
    (hT : ¬ T.Conforming (S.disks (TriangularDisks (kleinMesh 4)))) : HasK7Minor T.graph := by
  obtain ⟨x,R,hR,hMinor⟩ := S.exists_descent_of_nonconforming T (fixed_mesh_connected_diskLinks v) hS hT
  exact (fixed_mesh_enlargement_hasK7Minor (.split x R hR)).trans hMinor

end Paper2.Surfaces.KleinSquareMesh
