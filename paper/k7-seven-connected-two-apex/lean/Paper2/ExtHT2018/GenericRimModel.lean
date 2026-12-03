module

public import Paper2.ExtHT2018.RimModel
public import Paper2.ExtHT2018.Tripod

/-! Preserve the fourth rooted bag of a crossed rim and its escape. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {G : SimpleGraph V}

section Exterior

variable {U : Type} {F : SimpleGraph U} (M : Subdivision F G)

private theorem rim_branch_mem_iff {C : F.Subgraph} {i : U} :
    M.branch i ∈ (M.image C).verts ↔ i ∈ C.verts := by
  refine ⟨?_, fun h => Or.inl ⟨i, h, rfl⟩⟩
  rintro (⟨j, hj, he⟩ | ⟨u, v, h, hp⟩)
  · exact M.branch.injective he ▸ hj
  · rcases M.no_inner_branch (C.adj_sub h) i hp with rfl | rfl
    · exact h.fst_mem
    · exact h.snd_mem

private theorem exterior_meets_rim_at_branch {C : F.Subgraph}
    {x : V} (hx : x ∈ ((M.restrictEdges (deleteEdges_le C.edgeSet)).image ⊤).verts)
    (hc : x ∈ (M.image C).verts) :
    ∃ i ∈ C.verts, M.branch i = x := by
  rcases hx with ⟨i, _, rfl⟩ | ⟨u,v,h,hp⟩
  · exact ⟨i, (rim_branch_mem_iff M).mp hc, rfl⟩
  rcases hc with ⟨i, hi, rfl⟩ | ⟨a,b,h',hp'⟩
  · exact ⟨i, hi, rfl⟩
  have h₀ := deleteEdges_adj.mp ((⊤ : (F.deleteEdges C.edgeSet).Subgraph).adj_sub h)
  have he : s(u,v) ≠ s(a,b) := fun e => h₀.2 (e.symm ▸ h')
  obtain ⟨i, rfl, _, hi⟩ := M.disjoint_paths h₀.1 (C.adj_sub h') he x hp hp'
  exact ⟨i, hi.elim (fun e => e.symm ▸ h'.fst_mem) (fun e => e.symm ▸ h'.snd_mem), rfl⟩

private theorem exterior_model_owning_end [Finite U] {C : F.Subgraph}
    (hind : ∀ a ∈ C.verts, ∀ b ∈ C.verts, F.Adj a b → C.Adj a b)
    {y : V} (hy : y ∈ (M.image ⊤).verts \ (M.image C).verts) :
    let E := M.restrictEdges (deleteEdges_le C.edgeSet)
    ∃ w ∉ C.verts, ∃ N : MinorModel (F.deleteEdges C.edgeSet) G,
      (∀ i, M.branch i ∈ N.bag i ∧ N.bag i ⊆ (E.image ⊤).verts) ∧ y ∈ N.bag w := by
  classical
  let E := M.restrictEdges (deleteEdges_le C.edgeSet)
  by_cases h : y ∈ range M.branch
  · obtain ⟨w, rfl⟩ := h
    obtain ⟨N, hN⟩ := E.exists_minorModel
    exact ⟨w, fun h => hy.2 ((rim_branch_mem_iff M).mpr h), N, hN, (hN w).1⟩
  rcases hy.1 with ⟨w, _, rfl⟩ | ⟨u,v,huv,hpath⟩
  · exact (h ⟨w, rfl⟩).elim
  have hout : ¬ C.Adj u v := fun H => hy.2 (Or.inr ⟨u, v, H, hpath⟩)
  have e : (F.deleteEdges C.edgeSet).Adj u v := deleteEdges_adj.mpr ⟨huv, hout⟩
  by_cases hu : u ∈ C.verts
  · have hv : v ∉ C.verts := fun hv => hout (hind u hu v hv huv)
    have hr : y ∈ (E.path e.symm).support := by
      change y ∈ (M.path huv.symm).support
      rwa [M.reverse huv, Walk.support_reverse, List.mem_reverse]
    obtain ⟨N, hN, hyN⟩ := E.exists_minorModel_at_end e.symm hr (fun H => h ⟨u, H.symm⟩)
    exact ⟨v, hv, N, hN, hyN⟩
  · obtain ⟨N, hN, hyN⟩ := E.exists_minorModel_at_end e hpath (fun H => h ⟨v, H.symm⟩)
    exact ⟨u, hu, N, hN, hyN⟩

/-- Keep the fourth rooted rim bag and attach its escape to a vertex
outside the face, while retaining all old exterior contacts. -/
theorem exists_addTripod_minor_of_rooted_rim [Finite U] {C : F.Subgraph}
    (hInd : ∀ a ∈ C.verts, ∀ b ∈ C.verts, F.Adj a b → C.Adj a b)
    {K : G.Subgraph} (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image C).verts)
    (L : MinorModel (⊤ : SimpleGraph (Option C.verts)) G)
    (hLK : ∀ i, L.bag i ⊆ K.verts)
    (hroots : ∀ i : C.verts, M.branch i.val ∈ L.bag (some i))
    {d y : V} (hd : d ∈ L.bag none) (hy : y ∈ (M.image ⊤).verts \ (M.image C).verts)
    (p : G.Walk d y)
    (hboundary : ∀ x ∈ p.support, x ∈ K.verts ∨ x ∈ (M.image ⊤).verts → x = d ∨ x = y) :
    ∃ w ∉ C.verts, IsMinor (addTripod F (insert w C.verts)) G := by
  classical
  obtain ⟨w,hw,N,hN,hyN⟩ := exterior_model_owning_end M hInd hy
  let R (i : U) : Set V := if h : i ∈ C.verts then L.bag (some ⟨i,h⟩) else ∅
  let A (i : U) : Set V := N.bag i ∪ R i
  let r := p.bypass
  let P := {z | z ∈ r.dropLast.support}
  let B := L.bag none ∪ P
  have hR {i : U} (hi : i ∈ C.verts) : R i = L.bag (some ⟨i,hi⟩) := dite_eq_left hi
  have hRK (i : U) : R i ⊆ K.verts := by
    by_cases hi : i ∈ C.verts
    · rw [hR hi]; exact hLK _
    · simp [R,hi]
  have hNall {i : U} {z : V} (hz : z ∈ N.bag i) : z ∈ (M.image ⊤).verts := by
    rcases (hN i).2 hz with ⟨j,_,rfl⟩ | ⟨a,b,h,hz⟩
    · exact Or.inl ⟨j,trivial,rfl⟩
    · exact Or.inr ⟨a,b,(deleteEdges_le C.edgeSet) h,hz⟩
  have hAtRoot {i : U} {z : V} (hz : z ∈ N.bag i) (hK : z ∈ K.verts) :
      ∃ hi : i ∈ C.verts, z ∈ L.bag (some ⟨i,hi⟩) := by
    obtain ⟨j,hj,rfl⟩ := exterior_meets_rim_at_branch M ((hN i).2 hz) (hkiss ⟨hNall hz,hK⟩)
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (N.disjoint hn) hz (hN j).1
    subst j
    exact ⟨hj,hroots ⟨i,hj⟩⟩
  have hRdisj {i j : U} (hne : i ≠ j) : Disjoint (R i) (R j) := by
    by_cases hi : i ∈ C.verts <;> by_cases hj : j ∈ C.verts <;>
      simp only [R,hi,hj,dite_true,dite_false,empty_disjoint,disjoint_empty]
    exact L.disjoint (fun h => hne (congrArg Subtype.val (Option.some.inj h)))
  have hNR {i j : U} (hne : i ≠ j) : Disjoint (N.bag i) (R j) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨hi,hiL⟩ := hAtRoot hx (hRK j hx')
    exact Set.disjoint_left.mp (hRdisj hne) (hR hi ▸ hiL) hx'
  have hA (i : U) : (G.induce (A i)).Connected := by
    by_cases hi : i ∈ C.verts
    · change (G.induce (N.bag i ∪ R i)).Connected
      rw [hR hi]
      exact induce_union_connected (N.connected i).preconnected (L.connected (some ⟨i,hi⟩)).preconnected
        ⟨M.branch i,(hN i).1,hroots ⟨i,hi⟩⟩
    · change (G.induce (N.bag i ∪ R i)).Connected
      rw [show R i = ∅ from dite_eq_right hi,union_empty]
      exact N.connected i
  have hLold (i : U) : Disjoint (L.bag none) (A i) := by
    rw [Set.disjoint_left]
    intro z hz hzA
    rcases hzA with hz' | hz'
    · obtain ⟨hi,h⟩ := hAtRoot hz' (hLK none hz)
      exact Set.disjoint_left.mp (L.disjoint (by simp)) hz h
    · by_cases hi : i ∈ C.verts
      · exact Set.disjoint_left.mp (L.disjoint (by simp)) hz (hR hi ▸ hz')
      · rw [show R i = ∅ from dite_eq_right hi] at hz'
        exact hz'.elim
  have hdy : d ≠ y := fun h => hy.2 (hkiss ⟨hy.1,h ▸ hLK none hd⟩)
  have hr : ¬ r.Nil := Walk.not_nil_of_ne hdy
  have hc := r.support_dropLast_concat hr
  have hnd := p.bypass_isPath.support_nodup
  change r.support.Nodup at hnd
  rw [← hc,List.nodup_append'] at hnd
  have hPold (i : U) : Disjoint P (A i) := by
    rw [Set.disjoint_left]
    intro z hz hzA
    have hzP : z ∈ r.dropLast.support := hz
    have hzr : z ∈ r.support := by rw [← hc]; exact List.mem_append_left _ hzP
    have hza : z ∈ K.verts ∨ z ∈ (M.image ⊤).verts :=
      hzA.elim (fun hn => Or.inr (hNall hn)) (fun h => Or.inl (hRK i h))
    rcases hboundary z (p.support_bypass_subset_support hzr) hza with hd' | hy'
    · exact Set.disjoint_left.mp (hLold i) (hd'.symm ▸ hd) hzA
    · exact hnd.2.2 (hy' ▸ hzP) (List.mem_singleton_self y)
  have hB (i : U) : Disjoint B (A i) := (hLold i).union_left (hPold i)
  have hPort (i : U) (hi : i ∈ insert w C.verts) : ∃ z ∈ B, ∃ t ∈ A i, G.Adj z t := by
    rcases hi with rfl | hi
    · exact ⟨r.penultimate,Or.inr r.dropLast.end_mem_support,y,Or.inl hyN,r.adj_penultimate hr⟩
    · obtain ⟨z,hz,t,ht,he⟩ :=
        L.contact (show (⊤ : SimpleGraph (Option C.verts)).Adj none (some ⟨i,hi⟩) from by simp)
      exact ⟨z,Or.inl hz,t,Or.inr (hR hi ▸ ht),he⟩
  let bag : Option U → Set V
    | none => B
    | some i => A i
  refine ⟨w, hw, ⟨{
    bag := bag
    connected := ?_
    disjoint := ?_
    contact := ?_ }⟩⟩
  · rintro (_ | i)
    · exact induce_union_connected (L.connected none).preconnected
        r.dropLast.connected_induce_support.preconnected ⟨d,hd,r.dropLast.start_mem_support⟩
    · exact hA i
  · rintro (_ | i) (_ | j) hn
    · exact (hn rfl).elim
    · exact hB j
    · exact (hB i).symm
    · have hne : i ≠ j := fun h => hn (congrArg some h)
      exact ((N.disjoint hne).union_right (hNR hne)).union_left
        ((hNR hne.symm).symm.union_right (hRdisj hne))
  · rintro (_ | i) (_ | j) h
    · exact (h.ne rfl).elim
    · exact hPort j ((addTripod_none_some _ j).mp h)
    · obtain ⟨z,hz,t,ht,he⟩ := hPort i ((addTripod_some_none _ i).mp h)
      exact ⟨t,ht,z,hz,he.symm⟩
    · have hij := (addTripod_some_some _ i j).mp h
      by_cases he : C.Adj i j
      · obtain ⟨z,hz,t,ht,hzt⟩ := L.contact
          (show (⊤ : SimpleGraph (Option C.verts)).Adj (some ⟨i,he.fst_mem⟩) (some ⟨j,he.snd_mem⟩) from
            fun eq => hij.ne (congrArg Subtype.val (Option.some.inj eq)))
        exact ⟨z,Or.inr (hR he.fst_mem ▸ hz),t,Or.inr (hR he.snd_mem ▸ ht),hzt⟩
      · obtain ⟨z,hz,t,ht,hzt⟩ := N.contact (deleteEdges_adj.mpr ⟨hij,he⟩)
        exact ⟨z,Or.inl hz,t,Or.inl ht,hzt⟩

end Exterior

end Paper2.Surfaces.KleinSquareMesh
