import PaperFour.TableLift

namespace PaperFour.ListModel
open C21 C21.Graph Finset
open scoped Classical
theorem list_model : ∀ (G : Graph) (n : ℕ) (B : Fin n → Finset (Fin G.n)) (M : List (Fin n × Fin n)) (S : Fin 7 → List (Fin n)) (r : Fin 7 → Fin n), (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ e ∈ M, (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → (let adj := fun x y : Fin n => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G n B M S r hNonempty hWithin hDisjoint hEdges hCert
  rcases hCert with ⟨hStars, hPairs⟩
  refine TableLift.table_lift G n B M (fun i => (S i).toFinset) r
    hNonempty hWithin hDisjoint hEdges ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    have hn := (hPairs i j hij).1
    simp only [List.all_eq_true] at hn
    have h : u ∉ S j := by
      simpa using hn u (List.mem_toFinset.mp hui)
    exact h (List.mem_toFinset.mp huj)
  · intro i
    exact List.mem_toFinset.mpr (hStars i).1
  · intro i j hj hjr
    have hs := (hStars i).2
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hs
    rcases hs j (List.mem_toFinset.mp hj) with heq | hadj
    · exact (hjr heq).elim
    · exact hadj
  · intro i j hij
    have he := (hPairs i j hij).2
    simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at he
    obtain ⟨u, hu, v, hv, huv⟩ := he
    exact ⟨u, List.mem_toFinset.mpr hu, v, List.mem_toFinset.mpr hv, huv⟩

end PaperFour.ListModel

#print axioms PaperFour.ListModel.list_model
