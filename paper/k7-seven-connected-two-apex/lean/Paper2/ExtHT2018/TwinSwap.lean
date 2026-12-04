module

public import Paper2.ExtHT2018.TwinEscape

/-! Interchanging the sides of a split that separates the twins. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

private theorem Split.pullback_fixed (f : F ≃g F) {q : U} (hf : f q = q) (S : Split F q) :
    ∃ T : Split F q, T.first = f ⁻¹' S.first ∧ IsMinor T.graph S.graph := by
  classical
  let L := f ⁻¹' S.first
  have hAdj {a : U} : F.Adj q (f a) ↔ F.Adj q a := by
    conv_lhs => rw [← hf]
    exact f.map_adj_iff
  have hL : L ⊆ F.neighborSet q := fun a ha => hAdj.mp (S.subset ha)
  have hfL : f '' L = S.first := Set.image_preimage_eq _ f.surjective
  have hfR : f '' (F.neighborSet q \ L) = F.neighborSet q \ S.first := by
    ext a
    constructor
    · rintro ⟨b,⟨hb,hn⟩,rfl⟩
      exact ⟨hAdj.mpr hb,hn⟩
    · rintro ⟨ha,hn⟩
      obtain ⟨b,rfl⟩ := f.surjective a
      exact ⟨b,⟨hAdj.mp ha,hn⟩,rfl⟩
  let T : Split F q :=
    ⟨L,hL,by
      rw [← Set.ncard_image_of_injective L f.injective,hfL]
      exact S.first_size,by
      rw [← Set.ncard_image_of_injective (F.neighborSet q \ L) f.injective,hfR]
      exact S.second_size⟩
  have hEnds (a b : U) : (T.endpoint a b).map f = S.endpoint (f a) (f b) := by
    by_cases ha : a = q
    · subst a
      rw [hf]
      by_cases hb : f b ∈ S.first
      · rw [T.endpoint_of_first (show b ∈ T.first from hb),S.endpoint_of_first hb]
        exact congrArg some hf
      · rw [show T.endpoint q b = none from ite_eq_left ⟨rfl,hb⟩,
          show S.endpoint q (f b) = none from ite_eq_left ⟨rfl,hb⟩]
        rfl
    · have hn : f a ≠ q := fun e => ha (f.injective (e.trans hf.symm))
      rw [S.endpoint_of_ne hn,T.endpoint_of_ne ha]
      rfl
  let g : T.graph →g S.graph := ⟨Option.map f,fun {a b} h => by
    rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_,⟨s,t,h,rfl,rfl⟩ | ⟨s,t,h,rfl,rfl⟩⟩
    · exact h.elim
    · change S.graph.Adj (some (f q)) none
      rw [hf]
      exact S.first_mate_adj
    · change S.graph.Adj none (some (f q))
      rw [hf]
      exact S.first_mate_adj.symm
    · rw [hEnds,hEnds]
      exact S.adj_endpoint (f.toHom.map_adj h)
    · rw [hEnds,hEnds]
      exact (S.adj_endpoint (f.toHom.map_adj h)).symm⟩
  have hgi : Function.Injective g := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (Option.some_ne_none _ h.symm).elim
    · exact (Option.some_ne_none _ h).elim
    · exact congrArg some (f.injective (Option.some.inj h))
  exact ⟨T,rfl,⟨MinorModel.ofHom g hgi⟩⟩

/-- Flip the two sides and exchange the twins. This retains the named
old twin on the first side while moving every other original contact
from the old first side to the new second side. -/
theorem cubicTwin_split_reorient {v q : U} (hvq : F.Adj v q)
    (S : Split (cubicTwin F v) (some q)) (hv : some v ∈ S.first) (hz : none ∉ S.first) :
    ∃ T : Split (cubicTwin F v) (some q), some v ∈ T.first ∧ none ∉ T.first ∧
      (∀ a, a ≠ v → some a ∈ S.first → some a ∉ T.first) ∧ IsMinor T.graph S.graph := by
  obtain ⟨f,hfn,hfv,hfix⟩ := exists_cubicTwin_swap (F := F) v
  obtain ⟨T,hT,hm⟩ := S.flip.pullback_fixed f (hfix q hvq.ne.symm)
  have hnv : (cubicTwin F v).Adj (some q) none :=
    ((cubicTwin_adj_none_some v q).mpr hvq).symm
  refine ⟨T,?_,?_,?_,hm.trans S.flip_isMinor⟩
  · rw [hT]
    change f (some v) ∈ S.flip.first
    rw [hfv]
    exact ⟨hnv,hz⟩
  · rw [hT]
    change f none ∉ S.flip.first
    rw [hfn]
    exact fun h => h.2 hv
  · intro a ha hs
    rw [hT]
    change f (some a) ∉ S.flip.first
    rw [hfix a ha]
    exact fun h => h.2 hs

end Paper2.Surfaces.HegdeThomas
