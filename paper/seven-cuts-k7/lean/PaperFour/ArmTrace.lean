import PaperFour.EnlargeBag

namespace PaperFour.ArmTrace
open C21 C21.Graph Finset
open scoped Classical
theorem arm_trace : ∀ (G : Graph) (A M : Finset (Fin G.n)) (x y : Fin G.n), ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → x ∉ A → y ∉ A → x ≠ y → (∀ z ∈ M, z ∈ A ∨ z = x ∨ z = y) → ∀ z, Within H (fun u => u ∈ M) x z → (∃ C ⊆ A ∩ M, C.Nonempty ∧ (∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v) ∧ (∃ a ∈ C, G.graph.Adj x a) ∧ (∃ a ∈ C, G.graph.Adj y a)) ∨ z = x ∨ (∃ C ⊆ A ∩ M, z ∈ C ∧ (∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v) ∧ (∃ a ∈ C, G.graph.Adj x a)) := by
  classical
  intro G A M x y H hH hx _hy _hxy hM z p
  let P : Fin G.n → Prop := fun t =>
    (∃ C ⊆ A ∩ M, C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun w => w ∈ C) u v) ∧
      (∃ a ∈ C, G.graph.Adj x a) ∧ (∃ a ∈ C, G.graph.Adj y a)) ∨
    t = x ∨
    (∃ C ⊆ A ∩ M, t ∈ C ∧
      (∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun w => w ∈ C) u v) ∧
      (∃ a ∈ C, G.graph.Adj x a))
  have advance : ∀ u v, P u → H.Adj u v → v ∈ M → P v := by
    intro u v hu edge hv
    have hedge := (hH u v).mp edge
    rcases hu with hdone | hux | ⟨C, hC, huC, hconn, hxC⟩
    · exact Or.inl hdone
    · have hvA : v ∈ A := hedge.2.resolve_left (by
        intro huA
        rw [hux] at huA
        exact hx huA)
      refine Or.inr (Or.inr ⟨{v}, ?_, by simp, ?_, ?_⟩)
      · intro a ha
        rw [Finset.mem_singleton.mp ha]
        exact Finset.mem_inter.mpr ⟨hvA, hv⟩
      · intro a ha b hb
        have hab : a = b :=
          (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
        rw [← hab]
        exact Within.refl ha
      · refine ⟨v, by simp, ?_⟩
        simpa only [hux] using hedge.1
    · rcases hM v hv with hvA | hvx | hvy
      · refine Or.inr (Or.inr ⟨insert v C, ?_, Finset.mem_insert_self _ _, ?_, ?_⟩)
        · intro a ha
          rcases Finset.mem_insert.mp ha with hav | haC
          · rw [hav]
            exact Finset.mem_inter.mpr ⟨hvA, hv⟩
          · exact hC haC
        · exact PaperFour.EnlargeBag.enlarge_bag G C u v hconn huC hedge.1
        · obtain ⟨a, ha, hxa⟩ := hxC
          exact ⟨a, Finset.mem_insert.mpr (Or.inr ha), hxa⟩
      · exact Or.inr (Or.inl hvx)
      · refine Or.inl ⟨C, hC, ⟨u, huC⟩, hconn, hxC, ⟨u, huC, ?_⟩⟩
        simpa only [hvy] using hedge.1.symm
  have trace : ∀ {a b}, Within H (fun u => u ∈ M) a b → a = x → P b := by
    intro a b q
    induction q with
    | refl ha =>
        intro hax
        exact Or.inr (Or.inl hax)
    | step q adj hv ih =>
        intro hax
        exact advance _ _ (ih hax) adj hv
  exact trace p rfl

end PaperFour.ArmTrace

#print axioms PaperFour.ArmTrace.arm_trace
