module

public import Paper2.ExtHT2018.DiskIntersections
public import Paper2.ExtHT2018.ExpandedDoubleCover

/-! A triple that first loses its common disk at a split determines
the three neighbours of one split vertex. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {D : Disks F}

theorem IsCircuit.adj_iff_of_two_incident [Finite U] {C : F.Subgraph} (hC : IsCircuit C)
    {v a b : U} (ha : C.Adj v a) (hb : C.Adj v b) (hab : a ≠ b) (z : U) :
    C.Adj v z ↔ z = a ∨ z = b := by
  obtain ⟨p,q,_,h⟩ := exists_two_disk_neighbours hC v ha.fst_mem
  rcases (h a).mp ha with rfl | rfl <;> rcases (h b).mp hb with rfl | rfl
  all_goals first | exact (hab rfl).elim | simpa only [or_comm] using h z

theorem neighborSet_eq_three_of_disk_sectors [Finite U]
    (hc : ∀ C ∈ D, IsCircuit C)
    (hcover : ∀ e ∈ F.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    (hlink : ∀ v, (diskLink D v).Connected)
    {v a b c : U} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    {A B C : F.Subgraph} (hA : A ∈ D) (hB : B ∈ D) (hC : C ∈ D)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (hAa : A.Adj v a) (hAb : A.Adj v b)
    (hBb : B.Adj v b) (hBc : B.Adj v c)
    (hCc : C.Adj v c) (hCa : C.Adj v a) :
    F.neighborSet v = {a,b,c} := by
  classical
  let L := diskLink D v
  have next {a b c : U} {P Q : F.Subgraph}
      (hP : P ∈ D) (hQ : Q ∈ D) (hPQ : P ≠ Q)
      (hPa : P.Adj v a) (hPb : P.Adj v b) (hQa : Q.Adj v a) (hQc : Q.Adj v c)
      (hab : a ≠ b) (hac : a ≠ c)
      {x y : F.neighborSet v} (hx : x.val = a) (hxy : L.Adj x y) :
      y.val = b ∨ y.val = c := by
    have hs : ({P,Q} : Set F.Subgraph) ⊆ {E ∈ D | s(v,a) ∈ E.edgeSet} := by
      rintro _ (rfl | rfl)
      · exact ⟨hP,hPa⟩
      · exact ⟨hQ,hQa⟩
    have he := Set.eq_of_subset_of_ncard_le hs
      (by rw [Set.ncard_pair hPQ,hcover s(v,a) (P.adj_sub hPa)])
    obtain ⟨hne,E,hE,hsector⟩ := hxy
    have hea : E.Adj v a := (hsector a).mpr (Or.inl hx.symm)
    have hey : E.Adj v y.val := (hsector y.val).mpr (Or.inr rfl)
    have hm : E ∈ ({P,Q} : Set F.Subgraph) := he.symm ▸
      (show E ∈ {E ∈ D | s(v,a) ∈ E.edgeSet} from ⟨hE,hea⟩)
    have hya : y.val ≠ a := fun h => hne (Subtype.ext (hx.trans h.symm))
    rcases hm with rfl | rfl
    · exact Or.inl ((((hc _ hP).adj_iff_of_two_incident hPa hPb hab _).mp hey).resolve_left hya)
    · exact Or.inr ((((hc _ hQ).adj_iff_of_two_incident hQa hQc hac _).mp hey).resolve_left hya)
  have closed {x y : F.neighborSet v} (hx : x.val ∈ ({a,b,c} : Set U)) (hxy : L.Adj x y) :
      y.val ∈ ({a,b,c} : Set U) := by
    rcases hx with hx | hx | hx
    · exact (next hA hC hCA.symm hAa hAb hCa hCc hab hca.symm hx hxy).elim
        (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
    · exact (next hA hB hAB hAb hAa hBb hBc hab.symm hbc hx hxy).elim
        Or.inl (fun h => Or.inr (Or.inr h))
    · exact (next hB hC hBC hBc hBb hCc hCa hbc.symm hca hx hxy).elim
        (fun h => Or.inr (Or.inl h)) Or.inl
  have walk {x y : F.neighborSet v} (p : L.Walk x y) (hx : x.val ∈ ({a,b,c} : Set U)) :
      y.val ∈ ({a,b,c} : Set U) := by
    induction p with
    | nil => exact hx
    | cons h _ ih => exact ih (closed hx h)
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨p⟩ := (hlink v).preconnected ⟨a,A.adj_sub hAa⟩ ⟨z,hz⟩
    exact walk p (Or.inl rfl)
  · rintro _ (rfl | rfl | rfl)
    · exact A.adj_sub hAa
    · exact A.adj_sub hAb
    · exact B.adj_sub hBc

namespace Split

variable {v : U} (S : Split F v)

theorem split_mates_of_project_eq {x y : Option U}
    (h : x.getD v = y.getD v) (hne : x ≠ y) :
    (x = none ∧ y = some v) ∨ (x = some v ∧ y = none) := by
  cases x <;> cases y
  · exact (hne rfl).elim
  · exact Or.inl ⟨rfl,congrArg some h.symm⟩
  · exact Or.inr ⟨congrArg some h,rfl⟩
  · exact (hne (congrArg some h)).elim

theorem exists_lift_vertex_of_projected_mem {C : F.Subgraph} (hC : IsCircuit C)
    {x : Option U} (hx : x.getD v ∈ C.verts) :
    ∃ y ∈ (S.lift C).verts, y.getD v = x.getD v := by
  obtain ⟨z,hz⟩ := hC.incident hx
  exact ⟨_,(S.lift_adj_of_adj C hz).fst_mem,ExpansionProjection.projected_endpoint S _ _⟩

theorem mem_lift_of_projected_mem_of_ne {C : F.Subgraph} (hC : IsCircuit C)
    {x : Option U} (hx : x.getD v ∈ C.verts) (hne : x.getD v ≠ v) :
    x ∈ (S.lift C).verts := by
  obtain ⟨y,hy,he⟩ := S.exists_lift_vertex_of_projected_mem hC hx
  by_cases h : y = x
  · exact h ▸ hy
  · rcases split_mates_of_project_eq he h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      exact (hne rfl).elim

/-- If a lifted disk contains the other copy of a missing foot, and
both other feet separately share lifted disks with that foot, the other
copy has precisely the three feet as its neighbours. -/
theorem degree_three_mate_of_nonconfluent_triple [Finite U]
    (hc : ∀ C ∈ D, IsCircuit C) (hinter : DiskIntersections D)
    (hcover : ∀ e ∈ S.graph.edgeSet, {C ∈ S.disks D | e ∈ C.edgeSet}.ncard = 2)
    (hlink : ∀ w, (diskLink (S.disks D) w).Connected)
    {u mate x y : Option U} (he : u.getD v = mate.getD v) (hne : u ≠ mate)
    (hux : u.getD v ≠ x.getD v) (huy : u.getD v ≠ y.getD v) (hxy : x ≠ y)
    (hx : Confluent (S.disks D) u x) (hy : Confluent (S.disks D) u y)
    (hno : ∀ E ∈ S.disks D, u ∈ E.verts → x ∈ E.verts → y ∉ E.verts)
    {C : F.Subgraph} (hC : C ∈ D) (hmu : mate ∈ (S.lift C).verts)
    (hxC : x ∈ (S.lift C).verts) (hyC : y ∈ (S.lift C).verts) :
    S.graph.neighborSet mate = {u,x,y} := by
  obtain ⟨_,⟨A,hA,rfl⟩,huA,hxA⟩ := hx
  obtain ⟨_,⟨B,hB,rfl⟩,huB,hyB⟩ := hy
  have hAB : S.lift A ≠ S.lift B :=
    fun h => hno _ ⟨A,hA,rfl⟩ huA hxA (h.symm ▸ hyB)
  have huC : u ∉ (S.lift C).verts := fun h => hno _ ⟨C,hC,rfl⟩ h hxC hyC
  have hCA : S.lift C ≠ S.lift A := fun h => huC (h.symm ▸ huA)
  have hCB : S.lift C ≠ S.lift B := fun h => huC (h.symm ▸ huB)
  have home : u.getD v = v := by
    rcases split_mates_of_project_eq he hne with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  have contact {P : F.Subgraph} (hP : P ∈ D) (hCP : S.lift C ≠ S.lift P)
      (huP : u ∈ (S.lift P).verts) {z : Option U} (hzC : z ∈ (S.lift C).verts)
      (hzP : z ∈ (S.lift P).verts) (huz : u.getD v ≠ z.getD v) :
      (S.lift C).Adj mate z ∧ (S.lift P).Adj mate z := by
    have hproject := hinter hC hP (fun h => hCP (congrArg S.lift h)) huz
      ⟨he.symm ▸ S.lift_project_mem C hmu,S.lift_project_mem P huP⟩
      ⟨S.lift_project_mem C hzC,S.lift_project_mem P hzP⟩
    let s := S.endpoint (u.getD v) (z.getD v)
    let t := S.endpoint (z.getD v) (u.getD v)
    have hs : s.getD v = u.getD v := ExpansionProjection.projected_endpoint S _ _
    have ht : t.getD v = z.getD v := ExpansionProjection.projected_endpoint S _ _
    have hCst : (S.lift C).Adj s t := S.lift_adj_of_adj C hproject.1
    have hPst : (S.lift P).Adj s t := S.lift_adj_of_adj P hproject.2.1
    have hm : s = mate := by
      by_contra h
      have hu : s ≠ u := fun e => huC (e ▸ hCst.fst_mem)
      rcases split_mates_of_project_eq hs hu with ⟨hn,hu⟩ | ⟨hs,hu⟩
      · rcases split_mates_of_project_eq he hne with ⟨hu',_⟩ | ⟨_,hm⟩
        · exact Option.some_ne_none _ (hu.symm.trans hu')
        · exact h (hn.trans hm.symm)
      · rcases split_mates_of_project_eq he hne with ⟨_,hm⟩ | ⟨hu',_⟩
        · exact h (hs.trans hm.symm)
        · exact Option.some_ne_none _ (hu'.symm.trans hu)
    have hz : t = z := by
      by_contra hn
      have hzv : z.getD v = v := by
        rcases split_mates_of_project_eq ht hn with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
      exact huz (home.trans hzv.symm)
    exact ⟨hm ▸ hz ▸ hCst,hm ▸ hz ▸ hPst⟩
  have hadj {P : F.Subgraph} (huP : u ∈ (S.lift P).verts)
      (hmP : mate ∈ (S.lift P).verts) : (S.lift P).Adj mate u := by
    rcases split_mates_of_project_eq he hne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (S.lift_first_mate P).mpr (S.crosses_of_both_lift_vertices P huP hmP)
    · exact ((S.lift_first_mate P).mpr (S.crosses_of_both_lift_vertices P hmP huP)).symm
  obtain ⟨hCx,hAx⟩ := contact hA hCA huA hxC hxA hux
  obtain ⟨hCy,hBy⟩ := contact hB hCB huB hyC hyB huy
  have hall (Q : S.graph.Subgraph) (hQ : Q ∈ S.disks D) : IsCircuit Q := by
    obtain ⟨Q,hQ,rfl⟩ := hQ
    exact S.lift_isCircuit (hc Q hQ)
  exact neighborSet_eq_three_of_disk_sectors hall hcover hlink
    (fun h => hux (congrArg (fun z : Option U => z.getD v) h))
    hxy (fun h => huy (congrArg (fun z : Option U => z.getD v) h.symm))
    ⟨A,hA,rfl⟩ ⟨C,hC,rfl⟩ ⟨B,hB,rfl⟩ hCA.symm hCB hAB.symm
    (hadj huA hAx.fst_mem) hAx hCx hCy hBy (hadj huB hBy.fst_mem)

end Split

end Paper2.Surfaces.HegdeThomas
