import PaperFour.WalkExhaustive

namespace PaperFour.HfourExchangeWalkAndOmissions
open C21 C21.Graph Finset
open scoped Classical
private def hfourEdges : List (Fin 7 × Fin 7) :=
  [(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]

private def hfourWalk : List (List (Fin 7 × Fin 7)) :=
  [[(1,4),(2,3),(5,6)],
   [(0,3),(1,4),(5,6)],
   [(1,4),(2,3),(5,6)],
   [(0,1),(2,3),(5,6)],
   [(0,1),(2,4),(5,6)],
   [(0,3),(2,4),(5,6)],
   [(0,1),(2,4),(5,6)],
   [(0,1),(2,3),(5,6)],
   [(0,1),(2,3),(4,6)],
   [(0,1),(2,5),(4,6)],
   [(0,3),(2,5),(4,6)],
   [(0,1),(2,5),(4,6)],
   [(0,1),(2,3),(4,6)],
   [(1,5),(2,3),(4,6)],
   [(0,3),(1,5),(4,6)],
   [(0,3),(1,5),(2,4)],
   [(1,5),(2,4),(3,6)],
   [(0,1),(2,4),(3,6)],
   [(0,1),(2,5),(3,6)],
   [(1,4),(2,5),(3,6)],
   [(0,3),(1,4),(2,5)],
   [(1,4),(2,5),(3,6)]]

private theorem hfour_walk_certificate :
    ∃ w : List (List (Fin 7 × Fin 7)), w ≠ [] ∧
      (w.zip w.tail).all
        (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true ∧
      w.all (fun x => decide (x.length = 3 ∧
        (x.flatMap (fun e => [e.1,e.2])).Nodup) &&
        x.all (fun e => hfourEdges.contains e)) = true ∧
      (hfourEdges.all fun q => hfourEdges.all fun e => hfourEdges.all fun p =>
        !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup ||
          w.any (fun x => x.contains q && x.contains e && x.contains p)) = true := by
  refine ⟨hfourWalk, ?_, ?_, ?_, ?_⟩ <;> decide

private def hfourFits (q e r : Fin 7 × Fin 7) (k : Fin 7) : Bool :=
  decide [q.1,q.2,e.1,e.2,r.1,r.2,k].Nodup &&
    ([q.1,q.2,e.1,e.2].any fun s =>
      decide ((k,s) ∈ hfourEdges) || decide ((s,k) ∈ hfourEdges))

private def hfourVertices : List (Fin 7) := [0,1,2,3,4,5,6]

private theorem hfour_omission_certificate :
    (hfourEdges.all fun q => hfourEdges.all fun e =>
      !decide [q.1,q.2,e.1,e.2].Nodup ||
        hfourEdges.any (fun r => hfourVertices.any (hfourFits q e r))) = true := by
  decide

private theorem hfour_all_mem {α : Type*} {f : α → Bool} {xs : List α}
    (h : xs.all f = true) {a : α} (ha : a ∈ xs) : f a = true := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
      have hb : f b = true ∧ xs.all f = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using h
      rcases List.mem_cons.mp ha with hab | ha'
      · simpa only [hab] using hb.1
      · exact ih hb.2 ha'

private theorem hfour_mem_of_any {α : Type*} {f : α → Bool} {xs : List α}
    (h : xs.any f = true) : ∃ a ∈ xs, f a = true := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
      have hb : f b = true ∨ xs.any f = true := by
        simpa only [List.any_cons, Bool.or_eq_true] using h
      rcases hb with hb | ht
      · exact ⟨b, by simp, hb⟩
      · obtain ⟨a, ha, hfa⟩ := ih ht
        exact ⟨a, List.mem_cons.mpr (Or.inr ha), hfa⟩

private theorem hfour_omissions :
    ∀ q ∈ hfourEdges, ∀ e ∈ hfourEdges, [q.1,q.2,e.1,e.2].Nodup →
      ∃ i j k : Fin 7, [q.1,q.2,e.1,e.2,i,j,k].Nodup ∧
        (i,j) ∈ hfourEdges ∧
        ∃ s ∈ [q.1,q.2,e.1,e.2], (k,s) ∈ hfourEdges ∨ (s,k) ∈ hfourEdges := by
  intro q hq e he hn
  have ht := hfour_all_mem (hfour_all_mem hfour_omission_certificate hq) he
  rw [decide_eq_true hn] at ht
  have hw : (hfourEdges.any fun r => hfourVertices.any (hfourFits q e r)) = true := by
    simpa only [Bool.not_true, Bool.false_or] using ht
  obtain ⟨r, hr, hk⟩ := hfour_mem_of_any hw
  obtain ⟨k, _, hf⟩ := hfour_mem_of_any hk
  simp only [hfourFits, Bool.and_eq_true] at hf
  obtain ⟨s, hs, hadj⟩ := hfour_mem_of_any hf.2
  refine ⟨r.1, r.2, k, of_decide_eq_true hf.1, hr, s, hs, ?_⟩
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using hadj

theorem hfour_exchange_walk_and_omissions : ∀ E : List (Fin 7 × Fin 7), E = [(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] → (∃ w : List (List (Fin 7 × Fin 7)), w ≠ [] ∧ (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true ∧ w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true ∧ E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true) ∧ (∀ q ∈ E, ∀ e ∈ E, [q.1,q.2,e.1,e.2].Nodup → ∃ i j k : Fin 7, [q.1,q.2,e.1,e.2,i,j,k].Nodup ∧ (i,j) ∈ E ∧ ∃ s ∈ [q.1,q.2,e.1,e.2], (k,s) ∈ E ∨ (s,k) ∈ E) := by
  intro E hE
  rw [hE]
  exact ⟨hfour_walk_certificate, hfour_omissions⟩

end PaperFour.HfourExchangeWalkAndOmissions

#print axioms PaperFour.HfourExchangeWalkAndOmissions.hfour_exchange_walk_and_omissions
