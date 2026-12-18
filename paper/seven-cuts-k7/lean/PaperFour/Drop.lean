import PaperFour
import C21.EdgeContraction

namespace PaperFour.Drop
open C21 C21.Graph Finset
open scoped Classical
theorem common_obstruction : ∀ (G : Graph) (x y : Fin G.n) (e : G.graph.Adj x y),
    KConnected 7 (edgeContraction e) →
    ∀ v, G.graph.Adj v x → G.graph.Adj v y → G.deg v ≠ 7 := by
  intro G x y e hk v hvx hvy
  let F := makeFold G e.ne
  let H := edgeContraction e
  have hxmem : x ∈ G.neighbours v := (mem_neighbours G v x).2 hvx
  have hymem : y ∈ G.neighbours v := (mem_neighbours G v y).2 hvy
  have hsub : H.neighbours (F.q v) ⊆ ((G.neighbours v).erase x).image F.q := by
    intro w hw
    have hwAdj : H.graph.Adj (F.q v) w := (mem_neighbours H (F.q v) w).1 hw
    change F.q v ≠ w ∧ ∃ u p, F.q u = F.q v ∧ F.q p = w ∧ G.graph.Adj u p at hwAdj
    rcases hwAdj with ⟨-, u, p, hqu, hqp, hup⟩
    have hsame : u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
      exact F.same (a := u) (b := v) hqu
    rcases hsame with hu | ⟨-, hvyeq⟩ | ⟨-, hvxeq⟩
    · rw [hu] at hup
      by_cases hp : p = x
      · rw [hp, F.fold] at hqp
        exact mem_image.2 ⟨y, mem_erase.2 ⟨e.ne.symm, hymem⟩, hqp⟩
      · exact mem_image.2 ⟨p, mem_erase.2 ⟨hp, (mem_neighbours G v p).2 hup⟩, hqp⟩
    · exact absurd hvyeq hvy.ne
    · exact absurd hvxeq hvx.ne
  have hcards : (H.neighbours (F.q v)).card ≤ ((G.neighbours v).erase x).card := by
    refine le_trans (card_le_card hsub) ?_
    exact card_image_le
  have hle : H.deg (F.q v) ≤ G.deg v - 1 := by
    calc
      H.deg (F.q v) = (H.neighbours (F.q v)).card := (card_neighbours H (F.q v)).symm
      _ ≤ ((G.neighbours v).erase x).card := hcards
      _ = (G.neighbours v).card - 1 := card_erase_of_mem hxmem
      _ = G.deg v - 1 := by rw [card_neighbours]
  have hbound : 7 ≤ G.deg v - 1 := le_trans (degree_of_connected hk (F.q v)) hle
  intro hEq
  rw [hEq] at hbound
  change (7 : ℕ) ≤ 6 at hbound
  exact absurd hbound (Nat.not_succ_le_self 6)

end PaperFour.Drop
