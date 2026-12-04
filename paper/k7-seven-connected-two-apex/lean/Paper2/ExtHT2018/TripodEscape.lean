module

public import Paper2.ExtHT2018.TripodSwap
public import Paper2.ExtHT2018.TripodShorten
public import Paper2.ExtHT2018.TripodLeft

/-! A shortest-legged tripod escapes to the subdivision beyond all
three of its legs. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision.Tripod

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- Minimise the legs and choose the orientation of the core before
escaping. An escape to any leg would contradict the minimum, so the
second end is in the subdivision outside both the tripod segment
and the second side. -/
theorem exists_escape_beyond_legs [Finite U] [Finite V] (hG : WeaklyFourConnected G)
    (hsize : 5 ≤ Nat.card U) (h : ∃ M : Subdivision F G, Nonempty (Tripod M)) :
    ∃ (M : Subdivision F G) (P : Tripod M) (x y : V),
      x ∈ P.outer ∧ y ∈ (M.image ⊤).verts ∧ y ∉ (M.path P.edge).support ∧
      y ∉ (P.centre.append P.tail).support ∧
      ∃ r : G.Walk x y, r.IsPath ∧
        (∀ z ∈ r.support, z ∉ P.cut) ∧
        (∀ z ∈ r.support, z ∈ P.core → z = x) ∧
        (∀ z ∈ r.support, z ∈ P.tail.support → False) ∧
        ∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = y := by
  obtain ⟨M,P,hmin,x,y,hx,hy,r,hr,hCut,hCore,hFar⟩ :=
    exists_minimum_with_outer_escape hG hsize h
  have hxOld : x ∉ (M.image ⊤).verts :=
    fun hw => hCut x r.start_mem_support (P.outer_meets_image hx hw)
  have hxTail : x ∉ P.tail.support := fun h =>
    hCut x r.start_mem_support (Or.inr (Or.inr (P.outer_meets_centre hx
      ((Walk.mem_support_append_iff _ _).mpr (Or.inr h)))))
  have hyTail : y ∉ P.tail.support := by
    intro hyT
    obtain ⟨Q,hlt⟩ := P.exists_shorter_of_escape_to_tail hx hyT r hr hCut hCore hFar
    exact (not_lt_of_ge (hmin M Q)) hlt
  have hyOld : y ∈ (M.image ⊤).verts := hy.1.resolve_right hyTail
  have hySeg : y ∉ (M.path P.edge).support := by
    intro hyS
    rw [← P.segment_eq,Walk.mem_support_append_iff,Walk.mem_support_append_iff,
      Walk.mem_support_append_iff] at hyS
    rcases hyS with (((hL | hML) | hMR) | hR)
    · obtain ⟨Q,hlt⟩ := P.exists_shorter_of_escape_to_left hx hy hL r hr hCut hCore hFar
      exact (not_lt_of_ge (hmin M Q)) hlt
    · exact hy.2 (Or.inl (Or.inl (Or.inl (Or.inl hML))))
    · exact hy.2 (Or.inl (Or.inl (Or.inl (Or.inr hMR))))
    · have hL : y ∈ P.reverse.left.support := by
        change y ∈ P.right.reverse.support
        rwa [Walk.support_reverse,List.mem_reverse]
      have ho : x ∈ P.reverse.outer := P.reverse_outer.symm ▸ hx
      have hf : y ∈ P.reverse.far := P.reverse_far.symm ▸ hy
      have hc : ∀ z ∈ r.support, z ∉ P.reverse.cut := P.reverse_cut.symm ▸ hCut
      have hk : ∀ z ∈ r.support, z ∈ P.reverse.core → z = x := P.reverse_core.symm ▸ hCore
      have hf' : ∀ z ∈ r.support, z ∈ P.reverse.far → z = y := P.reverse_far.symm ▸ hFar
      obtain ⟨Q,hlt⟩ := P.reverse.exists_shorter_of_escape_to_left ho hf hL r hr hc hk hf'
      exact (not_lt_of_ge (hmin M Q)) (P.reverse_legLength ▸ hlt)
  have hyC : y ∉ (P.centre.append P.tail).support := by
    intro hw
    exact ((Walk.mem_support_append_iff _ _).mp hw).elim
      (fun h => hy.2 (Or.inl (Or.inr h))) hyTail
  refine ⟨M,P,x,y,hx,hyOld,hySeg,hyC,r,hr,hCut,hCore,?_,?_⟩
  · intro z hz ht
    have hk : z ∉ P.core := fun hw => hxTail (hCore z hz hw ▸ ht)
    exact hyTail (hFar z hz ⟨Or.inr ht,hk⟩ ▸ ht)
  · intro z hz hOld
    exact hFar z hz ⟨Or.inl hOld,fun hw => hxOld (hCore z hz hw ▸ hOld)⟩

end Paper2.Surfaces.HegdeThomas.Subdivision.Tripod
