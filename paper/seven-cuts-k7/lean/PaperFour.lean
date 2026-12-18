import DNRConnectivity
import SevenColour.Bridge

namespace PaperFour
open C21 C21.Graph Finset

/-- A nonempty union of components outside T, with a vertex left over. -/
def Cut (G : Graph) (T : Finset (Fin G.n)) : Prop :=
  ∃ A : Finset (Fin G.n), A.Nonempty ∧ Disjoint A T ∧
    G.boundary A ⊆ T ∧ ∃ b, b ∉ A ∧ b ∉ T

def SevenCutConclusion (G : Graph) : Prop :=
  ∀ T : Finset (Fin G.n), T.card = 7 → Cut G T → ∃ v, G.neighbours v = T

theorem eight_connected {G : Graph} (crit : SevenColour.CriticalAt 6 G)
    (main : SevenCutConclusion G) (deg : ∀ v, 8 ≤ G.deg v) : KConnected 8 G := by
  classical
  have hn : 8 < G.n := by
    by_cases h : Nonempty (Fin G.n)
    · obtain ⟨v⟩ := h
      have hs : G.neighbours v ⊂ univ := by
        refine ⟨subset_univ _, fun sub => ?_⟩
        exact ((G.mem_neighbours v v).mp (sub (mem_univ v))).ne rfl
      have lt := card_lt_card hs
      rw [card_univ, Fintype.card_fin, card_neighbours] at lt
      exact lt_of_le_of_lt (deg v) lt
    · have : IsEmpty (Fin G.n) := not_nonempty_iff.mp h
      exact (crit.1 ⟨⟨fun _ => 0, by intro x; exact isEmptyElim x⟩⟩).elim
  have ne : IsEmpty (G.graph ≃g Paper2.clique 7) := by
    refine ⟨fun e => ?_⟩
    have eq : G.n = 7 := by simpa using Fintype.card_congr e.toEquiv
    omega
  have c := (critical_iff_paper2 G).mp crit
  have conn := C21.Graph.ofPaper2Connected 7 G
    (Paper2.Mader1968b G.graph (Paper2.colourable_seven_of_minorMinimal c) c ne)
  refine ⟨hn, ?_⟩
  intro A B ha hb sep
  by_contra! small
  have seven := conn.2 A B ha hb sep
  have size : (G.boundary A).card = 7 := by omega
  obtain ⟨b, hb'⟩ := hb
  have cut : Cut G (G.boundary A) := by
    refine ⟨A, ha, disjoint_left.mpr ?_, Subset.rfl, b,
      fun h => disjoint_left.mp sep.1 h hb', ?_⟩
    · exact fun x hx h => ((mem_vertexBoundary _ _ _).mp h).1 hx
    · intro h
      obtain ⟨a, ha', e⟩ := ((mem_vertexBoundary _ _ _).mp h).2
      exact sep.2 a ha' b hb' e
  obtain ⟨v, hv⟩ := main _ size cut
  rw [← hv, card_neighbours] at size
  exact (Nat.not_lt.mpr (deg v)) (by omega)

#print axioms eight_connected
end PaperFour
