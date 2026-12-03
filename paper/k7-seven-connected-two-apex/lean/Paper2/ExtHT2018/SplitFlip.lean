module

public import Paper2.ExtHT2018.NestedSplit

/-! Interchanging the first and second sides of a split. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Split

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {v : U} (S : Split F v)

/-- Exchange the two shores of a split. -/
def flip : Split F v where
  first := F.neighborSet v \ S.first
  subset := sdiff_subset
  first_size := S.second_size
  second_size := by
    have h : F.neighborSet v \ (F.neighborSet v \ S.first) = S.first := by
      ext x
      exact ⟨fun hx => by by_contra h; exact hx.2 ⟨hx.1,h⟩,
        fun hx => ⟨S.subset hx, fun h => h.2 hx⟩⟩
    rw [h]
    exact S.first_size

/-- Swapping shores keeps exactly the same crossed disks. -/
theorem flip_crosses_iff (C : F.Subgraph) : S.flip.Crosses C ↔ S.Crosses C := by
  constructor
  · rintro ⟨a,ha,b,hb,hva,hvb⟩
    have hb' : b ∈ S.first := by
      by_contra h
      exact hb ⟨C.adj_sub hvb,h⟩
    exact ⟨b,hb',a,ha.2,hvb,hva⟩
  · rintro ⟨a,ha,b,hb,hva,hvb⟩
    exact ⟨b,⟨C.adj_sub hvb,hb⟩,a,fun h => h.2 ha,hvb,hva⟩

theorem flip_conforming_iff (D : Disks F) : S.flip.Conforming D ↔ S.Conforming D := by
  constructor
  · rintro ⟨A,hA,B,hB,hne,ha,hb,honly,hint⟩
    exact ⟨A,hA,B,hB,hne,(S.flip_crosses_iff A).mp ha,(S.flip_crosses_iff B).mp hb,
      fun C hC h => honly C hC ((S.flip_crosses_iff C).mpr h),hint⟩
  · rintro ⟨A,hA,B,hB,hne,ha,hb,honly,hint⟩
    exact ⟨A,hA,B,hB,hne,(S.flip_crosses_iff A).mpr ha,(S.flip_crosses_iff B).mpr hb,
      fun C hC h => honly C hC ((S.flip_crosses_iff C).mp h),hint⟩

theorem flip_endpoint [DecidableEq U] {a b : U} (h : F.Adj a b) :
    Equiv.swap none (some v) (S.flip.endpoint a b) = S.endpoint a b := by
  by_cases ha : a = v
  · subst a
    by_cases hb : b ∈ S.first
    · have h' : b ∉ S.flip.first := fun h => h.2 hb
      have he' : S.flip.endpoint v b = none := ite_eq_left ⟨rfl,h'⟩
      rw [he', S.endpoint_of_first hb, Equiv.swap_apply_left]
    · have h' : b ∈ S.flip.first := ⟨h,hb⟩
      have he' : S.endpoint v b = none := ite_eq_left ⟨rfl,hb⟩
      rw [S.flip.endpoint_of_first h', he', Equiv.swap_apply_right]
  · rw [S.flip.endpoint_of_ne ha, S.endpoint_of_ne ha, Equiv.swap_apply_of_ne_of_ne]
    · exact Option.some_ne_none _
    · exact fun h => ha (Option.some.inj h)

/-- Interchanging the two split vertices keeps all adjacencies. -/
noncomputable def flipHom : S.flip.graph →g S.graph := by
  classical
  refine ⟨Equiv.swap none (some v), fun {_ _} h => ?_⟩
  have hlink : S.graph.Adj (some v) none :=
    Or.inl (Or.inr ⟨Option.some_ne_none _, Or.inl ⟨rfl,rfl⟩⟩)
  rcases h with (h | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_, ⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩⟩
  · exact h.elim
  · simpa using hlink.symm
  · simpa using hlink
  · rw [S.flip_endpoint hab, S.flip_endpoint hab.symm]
    exact S.adj_endpoint hab
  · rw [S.flip_endpoint hab, S.flip_endpoint hab.symm]
    exact (S.adj_endpoint hab).symm

theorem flip_isMinor : IsMinor S.flip.graph S.graph := by
  classical
  exact ⟨MinorModel.ofHom S.flipHom (Equiv.swap none (some v)).injective⟩

end Paper2.Surfaces.HegdeThomas.Split

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- At the retained vertex of an earlier conforming split, a nonconforming
second split gives a complete minor of order seven whichever side holds
the other copy of the split vertex. -/
theorem hasK7Minor_of_nonconforming_split_at_retained
    {v : Vertex 4} (S : Split (kleinMesh 4) v) (T : Split S.graph (some v))
    (hS : S.Conforming (TriangularDisks (kleinMesh 4)))
    (hT : ¬ T.Conforming (S.disks (TriangularDisks (kleinMesh 4)))) : HasK7Minor T.graph := by
  by_cases hm : none ∈ T.first
  · have hm' : none ∉ T.flip.first := fun h => h.2 hm
    have hT' : ¬ T.flip.Conforming (S.disks (TriangularDisks (kleinMesh 4))) :=
      fun h => hT ((T.flip_conforming_iff _).mp h)
    exact (hasK7Minor_of_nonconforming_nested_split S T.flip hm' hS hT').trans T.flip_isMinor
  · exact hasK7Minor_of_nonconforming_nested_split S T hm hS hT

end Paper2.Surfaces.KleinSquareMesh
