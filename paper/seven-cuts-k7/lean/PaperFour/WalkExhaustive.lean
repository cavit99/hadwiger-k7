import PaperFour.WalkValid

namespace PaperFour.WalkExhaustive
open C21 C21.Graph Finset
open scoped Classical
theorem walk_exhaustive : ∀ (w : List (List (Fin 7 × Fin 7))), ∀ E : List (Fin 7 × Fin 7), w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true → E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true → ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ (w.map List.toFinset).toFinset := by
  intro w E hw hall q hq e he p hp hn
  have hAllQ := List.all_eq_true.mp hall q hq
  have hAllE := List.all_eq_true.mp hAllQ e he
  have hAllP := List.all_eq_true.mp hAllE p hp
  have hany : w.any (fun x => x.contains q && x.contains e && x.contains p) = true := by
    simpa [hn] using hAllP
  rcases List.any_eq_true.mp hany with ⟨x, hx, hcontains⟩
  have hmem : q ∈ x.toFinset ∧ e ∈ x.toFinset ∧ p ∈ x.toFinset := by
    first
    | simpa only [Bool.and_eq_true, List.contains_iff_mem, List.mem_toFinset,
        and_assoc] using hcontains
    | simpa [Bool.and_eq_true, and_assoc] using hcontains
  obtain ⟨hqx, hex, hpx⟩ := hmem
  have hqe : q ≠ e := by
    intro h
    apply (List.nodup_cons.mp hn).1
    simp [h]
  have hqp : q ≠ p := by
    intro h
    apply (List.nodup_cons.mp hn).1
    simp [h]
  have htail : [e.1, e.2, p.1, p.2].Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
  have hep : e ≠ p := by
    intro h
    apply (List.nodup_cons.mp htail).1
    simp [h]
  have hsub : ({q, e, p} : Finset (Fin 7 × Fin 7)) ⊆ x.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h
    · rw [h]
      exact hqx
    · rw [h]
      exact hex
    · rw [h]
      exact hpx
  have hqnot : q ∉ ({e, p} : Finset (Fin 7 × Fin 7)) := by
    simp [hqe, hqp]
  have henot : e ∉ ({p} : Finset (Fin 7 × Fin 7)) := by
    simpa only [Finset.mem_singleton] using hep
  have hcard : ({q, e, p} : Finset (Fin 7 × Fin 7)).card = 3 := by
    rw [Finset.card_insert_of_notMem hqnot, Finset.card_insert_of_notMem henot]
    <;> simp
  have hxcard := (PaperFour.WalkValid.walk_valid w E hw x hx).2.1
  have heq : ({q, e, p} : Finset (Fin 7 × Fin 7)) = x.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hxcard, hcard])
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, heq.symm⟩)

end PaperFour.WalkExhaustive

#print axioms PaperFour.WalkExhaustive.walk_exhaustive
