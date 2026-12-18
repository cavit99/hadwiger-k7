import PaperFour.WalkChain
import PaperFour.WalkValid
import PaperFour.WalkOverlap

namespace PaperFour.WalkTransfer
open C21 C21.Graph Finset
open scoped Classical
private theorem transfer_zip_pair {α β : Type} (f : α → β)
    (w : List α) (p : β × β)
    (hp : p ∈ (w.map f).zip (w.map f).tail) :
    ∃ q ∈ w.zip w.tail, q.1 ∈ w ∧ q.2 ∈ w ∧ (f q.1, f q.2) = p := by
  induction w with
  | nil => simp at hp
  | cons a w ih =>
      cases w with
      | nil => simp at hp
      | cons b w =>
          change p ∈ (f a, f b) :: ((b :: w).map f).zip ((b :: w).map f).tail at hp
          rcases List.mem_cons.mp hp with he | ht
          · refine ⟨(a, b), ?_, ?_, ?_, he.symm⟩
            · change (a, b) ∈ (a, b) :: (b :: w).zip (b :: w).tail
              exact List.mem_cons.mpr (Or.inl rfl)
            · simp
            · simp
          · obtain ⟨q, hq, ha, hb, he⟩ := ih ht
            refine ⟨q, ?_, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, he⟩
            change q ∈ (a, b) :: (b :: w).zip (b :: w).tail
            exact List.mem_cons.mpr (Or.inr hq)

theorem walk_transfer : ∀ (w : List (List (Fin 7 × Fin 7))), ∀ E : List (Fin 7 × Fin 7), w ≠ [] → (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true → w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true → let T := (w.map List.toFinset).toFinset; T.Nonempty ∧ (∀ x ∈ T, x.card = 3 ∧ ∀ e ∈ x, e ∈ E) ∧ (∀ (L : SimpleGraph (Finset (Fin 7 × Fin 7))), (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → ∀ x ∈ T, ∀ y ∈ T, Within L (fun v => v ∈ T) x y) := by
  intro w E hw hzip hvalid T
  have hmem (x : Finset (Fin 7 × Fin 7)) :
      x ∈ T ↔ x ∈ w.map List.toFinset := by
    change x ∈ (w.map List.toFinset).toFinset ↔ x ∈ w.map List.toFinset
    simp
  have hlift (a : List (Fin 7 × Fin 7)) (ha : a ∈ w) : a.toFinset ∈ T :=
    (hmem _).mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hv := PaperFour.WalkValid.walk_valid w E hvalid
  refine ⟨?_, ?_, ?_⟩
  · have hne : ∃ a, a ∈ w := by
      cases w with
      | nil => exact (hw rfl).elim
      | cons a w => exact ⟨a, by simp⟩
    obtain ⟨a, ha⟩ := hne
    exact ⟨a.toFinset, hlift a ha⟩
  · intro x hx
    obtain ⟨a, ha, he⟩ := List.mem_map.mp ((hmem x).mp hx)
    rw [← he]
    exact (hv a ha).2
  · intro L hL
    have hadj : ∀ p ∈ (w.map List.toFinset).zip (w.map List.toFinset).tail,
        L.Adj p.1 p.2 := by
      intro p hp
      obtain ⟨q, hq, ha, hb, he⟩ := transfer_zip_pair List.toFinset w p hp
      have htwo : (q.1.filter (fun e => q.2.contains e)).length = 2 := by
        simpa using (List.all_eq_true.mp hzip) q hq
      have ho := PaperFour.WalkOverlap.walk_overlap q.1 q.2
        (hv q.1 ha).1 (hv q.1 ha).2.1 htwo
      rw [← he]
      exact (hL q.1.toFinset (hlift q.1 ha) q.2.toFinset (hlift q.2 hb)).mpr ho
    have hchain := PaperFour.WalkChain.walk_chain
      (Finset (Fin 7 × Fin 7)) (w.map List.toFinset) L (fun v => v ∈ T)
      (fun v hv' => (hmem v).mpr hv') hadj
    intro x hx y hy
    exact hchain x ((hmem x).mp hx) y ((hmem y).mp hy)

end PaperFour.WalkTransfer

#print axioms PaperFour.WalkTransfer.walk_transfer
