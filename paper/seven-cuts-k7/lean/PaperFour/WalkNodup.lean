import PaperFour

namespace PaperFour.WalkNodup
open C21 C21.Graph Finset
open scoped Classical
theorem walk_nodup : ∀ x : List (Fin 7 × Fin 7), (x.flatMap (fun e => [e.1,e.2])).Nodup → x.Nodup := by
  intro x
  induction x with
  | nil =>
      intro _
      simp
  | cons e xs ih =>
      intro h
      rw [List.flatMap_cons, List.nodup_append] at h
      obtain ⟨_, hxs, hdis⟩ := h
      refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
      intro he
      have hleft : e.1 ∈ [e.1, e.2] := by simp
      have hright : e.1 ∈ xs.flatMap (fun p => [p.1, p.2]) :=
        List.mem_flatMap.mpr ⟨e, he, hleft⟩
      first
      | exact hdis e.1 hleft e.1 hright rfl
      | exact hdis e.1 hleft hright

end PaperFour.WalkNodup

#print axioms PaperFour.WalkNodup.walk_nodup
