import PaperFour.JoinSeven
import PaperFour.OtherSide

namespace PaperFour.PairMinor
open C21 C21.Graph Finset
open scoped Classical
theorem pair_uv_adj (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n)
    (hne : u ≠ v)
    (hW : ∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) :
    G.graph.Adj u v := by
  have hpath : Within G.graph (fun z => z ∉ T) u v := (hW v).mpr (Or.inr rfl)
  have hstep : ∀ {y : Fin G.n}, Within G.graph (fun z => z ∉ T) u y →
      G.graph.Adj y v → G.graph.Adj u v := by
    intro y q e
    rcases (hW y).mp q with hy | hy
    · rw [hy] at e
      exact e
    · exact (e.ne hy).elim
  cases hpath with
  | refl h => exact absurd rfl hne
  | step q e hz => exact hstep q e
theorem pair_minor : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), G.Critical →
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    u ≠ v → u ∉ T → v ∉ T →
    (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) →
    (∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y)) →
    C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G T u v hcrit hK hcard hcut hne hu hv hW hpack
  rcases hpack with ⟨A, B, hAT, hBT, hABdis, hAcard, hBcard, hBne, hAclique, hBconn, hABadj⟩
  have hAu : u ∉ A := fun h => hu (hAT h)
  have hAv : v ∉ A := fun h => hv (hAT h)
  have hle6 : (A ∪ B).card ≤ 6 := by
    rw [Finset.card_union_of_disjoint hABdis, hAcard]
    exact Nat.add_le_add_left hBcard 3
  have hex : ∃ t, t ∈ T ∧ t ∉ A ∪ B := by
    by_contra h
    have hsub : T ⊆ A ∪ B := by
      intro x hx
      by_contra hxU
      exact h ⟨x, hx, hxU⟩
    have hle : T.card ≤ (A ∪ B).card := Finset.card_le_card hsub
    rw [hcard] at hle
    exact Nat.not_succ_le_self 6 (le_trans hle hle6)
  obtain ⟨t, htT, htU⟩ := hex
  have htA : t ∉ A := fun h => htU (Finset.mem_union_left B h)
  have htB : t ∉ B := fun h => htU (Finset.mem_union_right A h)
  obtain ⟨C, htC, huC, hvC, hConly, hCconn, hSeeT⟩ :=
    PaperFour.OtherSide.remaining_bag G T u v hcrit hK hcard hcut hne hu hv hW t htT
  have hcomp :=
    PaperFour.PairFull.complete_pair_component G T u v hcrit hK hcard hcut hne hu hv hW
  have hnear : ∀ w ∈ T, G.graph.Adj u w ∧ G.graph.Adj v w := by
    classical
    intro w hw
    have hmemu : w ∈ G.neighbours u := by
      rw [hcomp.1]
      exact Finset.mem_insert.mpr (Or.inr hw)
    have hmemv : w ∈ G.neighbours v := by
      rw [hcomp.2]
      exact Finset.mem_insert.mpr (Or.inr hw)
    simp [neighbours] at hmemu hmemv
    exact ⟨hmemu, hmemv⟩
  have huv : G.graph.Adj u v := pair_uv_adj G T u v hne hW
  let S := insert u (insert v A)
  have huS : u ∉ insert v A := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hne h
    · exact hAu h
  have hScard : S.card = 5 := by
    change (insert u (insert v A)).card = 5
    rw [Finset.card_insert_of_notMem huS, Finset.card_insert_of_notMem hAv, hAcard]
  have hSB : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro x hxS hxB
    have hxT : x ∈ T := hBT hxB
    rcases Finset.mem_insert.mp hxS with hx | hx
    · rw [hx] at hxT
      exact hu hxT
    · rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx] at hxT
        exact hv hxT
      · exact Finset.disjoint_left.mp hABdis hx hxB
  have hSC : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro x hxS hxC
    rcases Finset.mem_insert.mp hxS with hx | hx
    · rw [hx] at hxC
      exact huC hxC
    · rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx] at hxC
        exact hvC hxC
      · exact htA (hConly x hxC (hAT hx) ▸ hx)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    exact htB (hConly x hxC (hBT hxB) ▸ hxB)
  have hSBadj : ∀ x ∈ S, ∃ y ∈ B, G.graph.Adj x y := by
    intro x hxS
    rcases Finset.mem_insert.mp hxS with hx | hx
    · rw [hx]
      obtain ⟨b, hb⟩ := hBne
      exact ⟨b, hb, (hnear b (hBT hb)).1⟩
    · rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]
        obtain ⟨b, hb⟩ := hBne
        exact ⟨b, hb, (hnear b (hBT hb)).2⟩
      · exact hABadj x hx
  have hSCadj : ∀ x ∈ S, ∃ y ∈ C, G.graph.Adj x y := by
    intro x hxS
    rcases Finset.mem_insert.mp hxS with hx | hx
    · rw [hx]
      exact ⟨t, htC, (hnear t htT).1⟩
    · rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]
        exact ⟨t, htC, (hnear t htT).2⟩
      · exact hSeeT x (hAT hx)
  have hBCadj : ∃ x ∈ B, ∃ y ∈ C, G.graph.Adj x y := by
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨c, hcC, hbc⟩ := hSeeT b (hBT hb)
    exact ⟨b, hb, c, hcC, hbc⟩
  have hSclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y := by
    intro x hxS y hyS hxy
    rcases Finset.mem_insert.mp hxS with hx | hx
    · rw [hx] at hxy ⊢
      rcases Finset.mem_insert.mp hyS with hy | hy
      · exact (hxy hy.symm).elim
      · rcases Finset.mem_insert.mp hy with hy | hy
        · rw [hy]
          exact huv
        · exact (hnear y (hAT hy)).1
    · rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx] at hxy ⊢
        rcases Finset.mem_insert.mp hyS with hy | hy
        · rw [hy]
          exact huv.symm
        · rcases Finset.mem_insert.mp hy with hy | hy
          · exact (hxy hy.symm).elim
          · exact (hnear y (hAT hy)).2
      · rcases Finset.mem_insert.mp hyS with hy | hy
        · rw [hy]
          exact ((hnear x (hAT hx)).1).symm
        · rcases Finset.mem_insert.mp hy with hy | hy
          · rw [hy]
            exact ((hnear x (hAT hx)).2).symm
          · exact hAclique x hx y hy hxy
  exact PaperFour.JoinSeven.clique_plus_two G S B C hScard hSclique hSB hSC hBC hBconn
    hCconn hSBadj hSCadj hBCadj

end PaperFour.PairMinor

#print axioms PaperFour.PairMinor.pair_minor
