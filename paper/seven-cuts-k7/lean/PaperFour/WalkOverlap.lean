import PaperFour

namespace PaperFour.WalkOverlap
open C21 C21.Graph Finset
open scoped Classical
theorem walk_overlap : ∀ x y : List (Fin 7 × Fin 7), x.Nodup → x.toFinset.card = 3 → (x.filter (fun e => y.contains e)).length = 2 → x.toFinset ≠ y.toFinset ∧ (x.toFinset ∩ y.toFinset).card = 2 := by
  intro x y hx hthree htwo
  have hn : (x.filter (fun e => y.contains e)).Nodup := by
    first
    | exact hx.filter _
    | exact List.Nodup.filter _ hx
    | exact?
  have he : (x.filter (fun e => y.contains e)).toFinset =
      x.toFinset ∩ y.toFinset := by
    ext e
    first
    | simp [List.contains_iff_mem] <;> done
    | simp
  have hc : (x.filter (fun e => y.contains e)).toFinset.card =
      (x.filter (fun e => y.contains e)).length := by
    first
    | exact List.toFinset_card_of_nodup hn
    | exact?
  have hi : (x.toFinset ∩ y.toFinset).card = 2 := by
    rw [← he, hc, htwo]
  refine ⟨?_, hi⟩
  intro h
  have hcard : x.toFinset.card = 2 := by
    simpa [← h] using hi
  exact (by decide : (3 : ℕ) ≠ 2) (hthree.symm.trans hcard)

end PaperFour.WalkOverlap

#print axioms PaperFour.WalkOverlap.walk_overlap
