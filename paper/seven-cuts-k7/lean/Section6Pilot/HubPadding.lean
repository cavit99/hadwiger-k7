import Section6Pilot.HubAttachments

namespace Section6Pilot.Hub
open C21 C21.Graph Finset Section6Pilot.Family

/-- The six slots of p + (0,) * (6 - len(p)), with ∅ standing for mask zero. -/
def padded (p : List Labels) (i : Fin 6) : Labels :=
  p[i.val]?.getD ∅

private theorem at_slot (p : List Labels) (hn : p.Nodup) (hc : p.length ≤ 6)
    (u : Labels) (hu : u ∈ insert ∅ p.toFinset)
    (budget : p.toFinset.card + (if u = ∅ then 1 else 0) ≤ 6) :
    ∃ i : Fin 6, padded p i = u := by
  rcases mem_insert.mp hu with rfl | hu
  · rw [List.toFinset_card_of_nodup hn, ite_eq_left rfl] at budget
    refine ⟨⟨p.length, by omega⟩, ?_⟩
    simp [padded]
  · obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
    refine ⟨⟨i, by omega⟩, ?_⟩
    simp [padded, List.getElem?_eq_getElem hi, e]

/-- Works for every enumeration of the member, not only the colour names
returned by the minor colouring. Two empty slots consume two spare colours. -/
theorem padded_pair {a b P Q : Labels} (p : List Labels) (hn : p.Nodup)
    (h : Supports a b P Q p.toFinset) :
    ∃ i j : Fin 6, i ≠ j ∧ padded p i ∩ a = P ∧ padded p j ∩ b = Q := by
  obtain ⟨u,hu,v,hv,d,budget,hp,hq⟩ := h
  have len := List.toFinset_card_of_nodup hn
  by_cases e : u = v
  · have eu := d e
    have ev := e.symm.trans eu
    rw [ite_eq_left eu, ite_eq_left ev] at budget
    refine ⟨⟨p.length, by omega⟩, ⟨p.length+1, by omega⟩, by simp, ?_, ?_⟩
    · simpa [padded, eu] using hp
    · simpa [padded, ev, List.getElem?_eq_none (show p.length ≤ p.length + 1 by omega)] using hq
  · obtain ⟨i,hi⟩ := at_slot p hn (by omega) u hu (by omega)
    obtain ⟨j,hj⟩ := at_slot p hn (by omega) v hv (by omega)
    exact ⟨i,j, fun he => e (hi.symm.trans ((congrArg (padded p) he).trans hj)),
      hi.symm ▸ hp, hj.symm ▸ hq⟩

/-- Direct graph-to-slots statement. The same member works for every
ordering of its blocks (the two indices may depend on that ordering). -/
theorem supports_padded {G : Graph} {T A B : Finset (Fin G.n)}
    (t : Fin 7 ≃ ↥T) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (nonempty : B.Nonempty) (r : Routed G t A) (a b : Labels)
    (ha : ∀ i ∈ a, Touch G (r.M i) r.H) (hb : ∀ i ∈ b, Touch G (r.M i) r.L)
    (P Q : Labels) (hp : P ⊆ a) (hq : Q ⊆ b) (dis : Disjoint P Q)
    (sp : Stable G t P) (sq : Stable G t Q) :
    ∃ p ∈ family G t B, ∀ l : List Labels, l.Nodup → l.toFinset = p →
      ∃ i j : Fin 6, i ≠ j ∧ padded l i ∩ a = P ∧ padded l j ∩ b = Q := by
  obtain ⟨p,hm,h⟩ := supports t crit sep cut nonempty r a b ha hb P Q hp hq dis sp sq
  exact ⟨p,hm,fun l hn e => padded_pair l hn (e.symm ▸ h)⟩

#print axioms padded_pair
#check supports_padded
#print axioms supports_padded
end Section6Pilot.Hub
