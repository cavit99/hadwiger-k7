import PaperFour

namespace PaperFour.CompletionC1
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c1 : ∀ q ∈ ([(1,2),(1,3),(2,6),(3,6)] : List (Fin 7 × Fin 7)), q ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ ∀ e ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → ∃ p ∈ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)), (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) ∧ (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · constructor
    · decide +kernel
    · intro e he hdis
      rcases List.mem_cons.mp he with rfl | he
      · exact Exists.intro ((3 : Fin 7), (6 : Fin 7)) <| by
          refine And.intro ?_ (And.intro ?_ ?_)
          all_goals decide +kernel
      · rcases List.mem_cons.mp he with rfl | he
        · exact Exists.intro ((3 : Fin 7), (6 : Fin 7)) <| by
            refine And.intro ?_ (And.intro ?_ ?_)
            all_goals decide +kernel
        · rcases List.mem_cons.mp he with rfl | he
          · rcases hdis with ⟨h1, h2, h3, h4⟩
            first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
          · rcases List.mem_cons.mp he with rfl | he
            · rcases hdis with ⟨h1, h2, h3, h4⟩
              first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
            · rcases List.mem_cons.mp he with rfl | he
              · rcases hdis with ⟨h1, h2, h3, h4⟩
                first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
              · rcases List.mem_cons.mp he with rfl | he
                · rcases hdis with ⟨h1, h2, h3, h4⟩
                  first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                · rcases List.mem_cons.mp he with rfl | he
                  · rcases hdis with ⟨h1, h2, h3, h4⟩
                    first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                  · rcases List.mem_cons.mp he with rfl | he
                    · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                        refine And.intro ?_ (And.intro ?_ ?_)
                        all_goals decide +kernel
                    · rcases List.mem_cons.mp he with rfl | he
                      · exact Exists.intro ((0 : Fin 7), (5 : Fin 7)) <| by
                          refine And.intro ?_ (And.intro ?_ ?_)
                          all_goals decide +kernel
                      · rcases List.mem_cons.mp he with rfl | he
                        · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                            refine And.intro ?_ (And.intro ?_ ?_)
                            all_goals decide +kernel
                        · cases he
  · rcases List.mem_cons.mp hq with rfl | hq
    · constructor
      · decide +kernel
      · intro e he hdis
        rcases List.mem_cons.mp he with rfl | he
        · exact Exists.intro ((2 : Fin 7), (6 : Fin 7)) <| by
            refine And.intro ?_ (And.intro ?_ ?_)
            all_goals decide +kernel
        · rcases List.mem_cons.mp he with rfl | he
          · exact Exists.intro ((2 : Fin 7), (6 : Fin 7)) <| by
              refine And.intro ?_ (And.intro ?_ ?_)
              all_goals decide +kernel
          · rcases List.mem_cons.mp he with rfl | he
            · rcases hdis with ⟨h1, h2, h3, h4⟩
              first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
            · rcases List.mem_cons.mp he with rfl | he
              · rcases hdis with ⟨h1, h2, h3, h4⟩
                first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
              · rcases List.mem_cons.mp he with rfl | he
                · rcases hdis with ⟨h1, h2, h3, h4⟩
                  first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                · rcases List.mem_cons.mp he with rfl | he
                  · rcases hdis with ⟨h1, h2, h3, h4⟩
                    first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                  · rcases List.mem_cons.mp he with rfl | he
                    · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                        refine And.intro ?_ (And.intro ?_ ?_)
                        all_goals decide +kernel
                    · rcases List.mem_cons.mp he with rfl | he
                      · rcases hdis with ⟨h1, h2, h3, h4⟩
                        first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                      · rcases List.mem_cons.mp he with rfl | he
                        · exact Exists.intro ((0 : Fin 7), (5 : Fin 7)) <| by
                            refine And.intro ?_ (And.intro ?_ ?_)
                            all_goals decide +kernel
                        · rcases List.mem_cons.mp he with rfl | he
                          · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                              refine And.intro ?_ (And.intro ?_ ?_)
                              all_goals decide +kernel
                          · cases he
    · rcases List.mem_cons.mp hq with rfl | hq
      · constructor
        · decide +kernel
        · intro e he hdis
          rcases List.mem_cons.mp he with rfl | he
          · exact Exists.intro ((1 : Fin 7), (3 : Fin 7)) <| by
              refine And.intro ?_ (And.intro ?_ ?_)
              all_goals decide +kernel
          · rcases List.mem_cons.mp he with rfl | he
            · exact Exists.intro ((1 : Fin 7), (3 : Fin 7)) <| by
                refine And.intro ?_ (And.intro ?_ ?_)
                all_goals decide +kernel
            · rcases List.mem_cons.mp he with rfl | he
              · rcases hdis with ⟨h1, h2, h3, h4⟩
                first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
              · rcases List.mem_cons.mp he with rfl | he
                · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                    refine And.intro ?_ (And.intro ?_ ?_)
                    all_goals decide +kernel
                · rcases List.mem_cons.mp he with rfl | he
                  · exact Exists.intro ((0 : Fin 7), (5 : Fin 7)) <| by
                      refine And.intro ?_ (And.intro ?_ ?_)
                      all_goals decide +kernel
                  · rcases List.mem_cons.mp he with rfl | he
                    · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                        refine And.intro ?_ (And.intro ?_ ?_)
                        all_goals decide +kernel
                    · rcases List.mem_cons.mp he with rfl | he
                      · rcases hdis with ⟨h1, h2, h3, h4⟩
                        first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                      · rcases List.mem_cons.mp he with rfl | he
                        · rcases hdis with ⟨h1, h2, h3, h4⟩
                          first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                        · rcases List.mem_cons.mp he with rfl | he
                          · rcases hdis with ⟨h1, h2, h3, h4⟩
                            first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                          · rcases List.mem_cons.mp he with rfl | he
                            · rcases hdis with ⟨h1, h2, h3, h4⟩
                              first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                            · cases he
      · rcases List.mem_cons.mp hq with rfl | hq
        · constructor
          · decide +kernel
          · intro e he hdis
            rcases List.mem_cons.mp he with rfl | he
            · exact Exists.intro ((1 : Fin 7), (2 : Fin 7)) <| by
                refine And.intro ?_ (And.intro ?_ ?_)
                all_goals decide +kernel
            · rcases List.mem_cons.mp he with rfl | he
              · exact Exists.intro ((1 : Fin 7), (2 : Fin 7)) <| by
                  refine And.intro ?_ (And.intro ?_ ?_)
                  all_goals decide +kernel
              · rcases List.mem_cons.mp he with rfl | he
                · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                    refine And.intro ?_ (And.intro ?_ ?_)
                    all_goals decide +kernel
                · rcases List.mem_cons.mp he with rfl | he
                  · rcases hdis with ⟨h1, h2, h3, h4⟩
                    first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                  · rcases List.mem_cons.mp he with rfl | he
                    · exact Exists.intro ((0 : Fin 7), (5 : Fin 7)) <| by
                        refine And.intro ?_ (And.intro ?_ ?_)
                        all_goals decide +kernel
                    · rcases List.mem_cons.mp he with rfl | he
                      · exact Exists.intro ((0 : Fin 7), (4 : Fin 7)) <| by
                          refine And.intro ?_ (And.intro ?_ ?_)
                          all_goals decide +kernel
                      · rcases List.mem_cons.mp he with rfl | he
                        · rcases hdis with ⟨h1, h2, h3, h4⟩
                          first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                        · rcases List.mem_cons.mp he with rfl | he
                          · rcases hdis with ⟨h1, h2, h3, h4⟩
                            first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                          · rcases List.mem_cons.mp he with rfl | he
                            · rcases hdis with ⟨h1, h2, h3, h4⟩
                              first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                            · rcases List.mem_cons.mp he with rfl | he
                              · rcases hdis with ⟨h1, h2, h3, h4⟩
                                first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3 rfl).elim | exact (h4 rfl).elim
                              · cases he
        · cases hq

end PaperFour.CompletionC1

#print axioms PaperFour.CompletionC1.completion_c1
