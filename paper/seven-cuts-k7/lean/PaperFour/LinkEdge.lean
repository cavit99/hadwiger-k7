import PaperFour.LinkTwo

namespace PaperFour.LinkEdge
open C21 C21.Graph Finset
open scoped Classical
theorem link_edge : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); ∀ a b c d, [a,b,c,d].Nodup → G.graph.Adj (t a) (t b) → linked a b c d := by
  classical
  intro G t A ht hout hconn hadj
  dsimp only
  intro a b c d hn he
  have ha : a ∉ [b, c, d] := (List.nodup_cons.mp hn).1
  have htail : [b, c, d].Nodup := (List.nodup_cons.mp hn).2
  have hb : b ∉ [c, d] := (List.nodup_cons.mp htail).1
  have hnot (i : Fin 7) (hic : i ≠ c) (hid : i ≠ d) :
      t i ∉ insert (t c) (insert (t d) A) := by
    have hc : t i ≠ t c := fun h => hic (ht h)
    have hd : t i ≠ t d := fun h => hid (ht h)
    simp [hc, hd, hout i]
  have haY : t a ∉ insert (t c) (insert (t d) A) := by
    apply hnot a
    · intro h
      exact ha (by simp [h])
    · intro h
      exact ha (by simp [h])
  have hbY : t b ∉ insert (t c) (insert (t d) A) := by
    apply hnot b
    · intro h
      exact hb (by simp [h])
    · intro h
      exact hb (by simp [h])
  refine ⟨{t a, t b}, insert (t c) (insert (t d) A), ?_,
    by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h
    · rw [h] at hv
      exact haY hv
    · rw [h] at hv
      exact hbY hv
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h <;> simp [h]
  · intro u hu
    exact hu
  · exact (PaperFour.LinkTwo.link_two G (t a) (t b) A hconn (hadj a) (hadj b)).2 he
  · exact (PaperFour.LinkTwo.link_two G (t c) (t d) A hconn (hadj c) (hadj d)).1

end PaperFour.LinkEdge

#print axioms PaperFour.LinkEdge.link_edge
