import PaperFour.WalkNodup

namespace PaperFour.WalkValid
open C21 C21.Graph Finset
open scoped Classical
theorem walk_valid : ∀ (w : List (List (Fin 7 × Fin 7))), ∀ E : List (Fin 7 × Fin 7), w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true → ∀ x ∈ w, x.Nodup ∧ x.toFinset.card = 3 ∧ ∀ e ∈ x.toFinset, e ∈ E := by
  intro w E h x hx
  have hx' := List.all_eq_true.mp h x hx
  have hcheck : (x.length = 3 ∧ (x.flatMap (fun e => [e.1, e.2])).Nodup) ∧
      x.all (fun e => E.contains e) = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hx'
  obtain ⟨⟨hlen, hend⟩, hall⟩ := hcheck
  have hn := PaperFour.WalkNodup.walk_nodup x hend
  refine ⟨hn, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hn, hlen]
  · intro e he
    have he' := List.all_eq_true.mp hall e (List.mem_toFinset.mp he)
    simpa using he'

end PaperFour.WalkValid

#print axioms PaperFour.WalkValid.walk_valid
