import PaperFour.CTwelveOrientedExchangeWithOwnedFourRoots
import PaperFour.CTwelveSingleFromOwnedFourRootCompletion
import PaperFour.CTwelveFinishFromSingleAndSameFourRoots
import PaperFour.CriticalSixNoSevenAtCut

namespace PaperFour.CTwelveExcludedFromDiskRuleAndCompletion
open C21 C21.Graph Finset
open scoped Classical
theorem ctwelve_excluded_from_disk_rule_and_completion : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → T.card = 7 → PaperFour.Cut G T → G.Separated A B → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → (∀ U ∈ [A,B], (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) ∧ (∀ z ∈ T, ∃ u ∈ U, G.graph.Adj z u)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let pair := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ U ∈ [A,B], ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ pair U a b c d → ¬ G.graph.Adj (t i) (t j) → (∀ u ∈ [a,b,c,d], G.graph.Adj (t k) (t u)) ∧ G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t a) (t d) ∧ G.graph.Adj (t b) (t c) ∧ G.graph.Adj (t b) (t d)) → (∀ (D : Finset (Fin G.n)) (s : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5) (J : Finset (Fin 5 × Fin 5)) (K : SimpleGraph (Fin 5)), (∀ i : Fin 5, s i ∈ D ∧ c (s i) = i) → (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y) → (∀ e ∈ J, e.1 < e.2) → (∀ i j : Fin 5, K.Adj i j ↔ (i,j) ∈ J ∨ (j,i) ∈ J) → (∀ i j k : Fin 5, K.Adj i j → K.Adj j k → ¬ K.Adj k i) → J.card ≤ 6 → (∀ e ∈ J, Within G.graph (fun x => x ∈ D ∧ (c x = e.1 ∨ c x = e.2)) (s e.1) (s e.2)) → ∃ N : C21.Model K G.graph, (∀ i : Fin 5, N.bag i (s i)) ∧ (∀ (i : Fin 5) (x : Fin G.n), N.bag i x → x ∈ D)) → False := by
  intro G A B T t hcrit hcard hcut hsep hpart hinj ht hconn hind
  dsimp only
  intro hE hpair hdisk
  obtain ⟨X, Y, M, horient, hroot, hbag, hforbid⟩ :=
    PaperFour.CTwelveOrientedExchangeWithOwnedFourRoots.ctwelve_oriented_exchange_with_owned_four_roots
      G A B T t hcrit hsep hcard hpart hinj ht hconn hind hE hpair
  have hsepXY : G.Separated X Y := by
    rcases horient with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · simpa only [hX, hY] using hsep
    · rw [hX, hY]
      exact ⟨hsep.1.symm, fun y hy x hx hyx => hsep.2 x hx y hy hyx.symm⟩
  have hpartXY (z : Fin G.n) : z ∈ T ↔ z ∉ X ∧ z ∉ Y := by
    rcases horient with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · simpa only [hX, hY] using hpart z
    · rw [hX, hY, hpart z]
      exact and_comm
  have hside (U : Finset (Fin G.n)) (hU : U ∈ [X, Y]) : U ∈ [A, B] := by
    rcases horient with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · simpa only [hX, hY] using hU
    · simpa [hX, hY, or_comm] using hU
  have hconnXY := fun U hU => hconn U (hside U hU)
  have hpairXY := fun U hU => hpair U (hside U hU)
  have hXY : Disjoint X Y := hsepXY.1
  have hYX : Disjoint Y X := hXY.symm
  have hXT : Disjoint X T := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzX hzT
    exact ((hpartXY z).mp hzT).1 hzX
  have hYT : Disjoint Y T := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzY hzT
    exact ((hpartXY z).mp hzT).2 hzY
  have hYXT : Disjoint Y (X ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzY hz
    rcases Finset.mem_union.mp hz with hzX | hzT
    · exact Finset.disjoint_left.mp hYX hzY hzX
    · exact Finset.disjoint_left.mp hYT hzY hzT
  have hXYT : Disjoint X (Y ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzX hz
    rcases Finset.mem_union.mp hz with hzY | hzT
    · exact Finset.disjoint_left.mp hXY hzX hzY
    · exact Finset.disjoint_left.mp hXT hzX hzT
  have hXTY : Disjoint (X ∪ T) Y := hYXT.symm
  have hYTX : Disjoint (Y ∪ T) X := hXYT.symm
  have hnoDouble := fun q hq e he p hp hn => (hforbid q hq e he p hp hn).1
  have hnoTriple := fun q hq e he p hp hn => (hforbid q hq e he p hp hn).2
  have hsingle :=
    PaperFour.CTwelveSingleFromOwnedFourRootCompletion.ctwelve_single_from_owned_four_root_completion
      G X Y T t hcrit hinj ht hYXT hind hE M hroot hbag hnoDouble
  exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T hcrit hcard hcut
    (PaperFour.CTwelveFinishFromSingleAndSameFourRoots.ctwelve_finish_from_single_and_same_four_roots
      G X Y T t hinj ht hXY
      (fun i => (hpartXY (t i)).mp ((ht (t i)).mpr ⟨i, rfl⟩))
      hind hE M hroot hbag hsingle hnoDouble hnoTriple hdisk)

end PaperFour.CTwelveExcludedFromDiskRuleAndCompletion

#print axioms PaperFour.CTwelveExcludedFromDiskRuleAndCompletion.ctwelve_excluded_from_disk_rule_and_completion
