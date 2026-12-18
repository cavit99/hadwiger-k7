import PaperFour.TwoAdjacentSetsFromSelectedTripod
import PaperFour.CTenFinishWithTransportedTwoSets

namespace PaperFour.CTenFinalMinorFromSelectedTripod
open C21 C21.Graph Finset
open scoped Classical
theorem cten_final_minor_from_selected_tripod : ∀ (G : Graph) (A B T S : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), KConnected 7 G → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → Disjoint A B → (∀ i : Fin 7, t i ∉ A ∧ t i ∉ B) → G.boundary B = T → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let W := T \ ({0,2,3} : Finset (Fin 7)).image t; S ⊆ B → 3 ≤ S.card → (G.boundary S).card = 7 → W ⊆ G.boundary S → (∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun z => z ∈ S) x y) → (∃ H L : Finset (Fin G.n), H ⊆ S ∧ L ⊆ S ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ (∀ x ∈ H, ∀ y ∈ H, Within G.graph (fun z => z ∈ H) x y) ∧ (∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun z => z ∈ L) x y) ∧ (∀ d ∈ G.boundary S \ W, (∃ x ∈ H, G.graph.Adj d x) ∧ (∃ y ∈ L, G.graph.Adj d y))) → (∀ k ∈ ({2,3,4} : Finset (Fin 7)), ∃ X : Fin 7 → Finset (Fin G.n), (∀ i : Fin 7, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i : Fin 7, ∀ u ∈ X i, ∀ v ∈ X i, Within G.graph (fun z => z ∈ X i) u v) ∧ (∀ i j : Fin 7, i ≠ j → i ∉ ({0,k} : Finset (Fin 7)) → j ∉ ({0,k} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → ∃ u ∈ X i, ∃ v ∈ X j, G.graph.Adj u v)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G A B T S t hG ht hT hAB htAB hBT E hE W hSB hSc hBd hWS hS hTrip hA
  have hWB : W ⊆ G.boundary B := by
    rw [hBT]
    intro z hz
    exact (Finset.mem_sdiff.mp hz).1
  have hRange (z : Fin G.n) : z ∈ G.boundary B ↔ ∃ i : Fin 7, t i = z := by
    rw [hBT]
    exact hT z
  have htW (i : Fin 7) : t i ∈ W ↔ i ∉ ({0,2,3} : Finset (Fin 7)) := by
    change t i ∈ T \ ({0,2,3} : Finset (Fin 7)).image t ↔ _
    rw [Finset.mem_sdiff]
    constructor
    · intro hi him
      exact hi.2 (Finset.mem_image.mpr ⟨i, him, rfl⟩)
    · intro hi
      refine ⟨(hT (t i)).2 ⟨i, rfl⟩, ?_⟩
      intro him
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp him
      exact hi (ht hji ▸ hj)
  obtain ⟨M, X, Y, hXS, hYS, hXne, hYne, hXY, hX, hY, hEdge,
    hM, hMM, hEither, hDouble⟩ :=
    PaperFour.TwoAdjacentSetsFromSelectedTripod.two_adjacent_sets_from_selected_tripod
      G B S W t hG hSB hSc hS hBd hWB hWS ht hRange hTrip
  let Contact (i : Fin 7) (Q : Finset (Fin G.n)) : Prop :=
    ∃ u ∈ M i, ∃ v ∈ Q, G.graph.Adj u v
  obtain ⟨H, L, hHS, hLS, hHne, hLne, hHL, hH, hL, hHLedge,
    hContact, hBoth, hH4⟩ :
      ∃ H L : Finset (Fin G.n),
        H ⊆ S ∧ L ⊆ S ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧
        (∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v) ∧
        (∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v) ∧
        (∃ u ∈ H, ∃ v ∈ L, G.graph.Adj u v) ∧
        (∀ i : Fin 7, Contact i H ∨ Contact i L) ∧
        (∀ i ∈ ({0,2,3} : Finset (Fin 7)), Contact i H ∧ Contact i L) ∧
        Contact 4 H := by
    have hd (i : Fin 7) (hi : i ∈ ({0,2,3} : Finset (Fin 7))) :
        Contact i X ∧ Contact i Y :=
      hDouble i (fun hw => (htW i).1 hw hi)
    rcases hEither 4 with h4 | h4
    · exact ⟨X, Y, hXS, hYS, hXne, hYne, hXY, hX, hY, hEdge, hEither, hd, h4⟩
    · have hEdge' : ∃ u ∈ Y, ∃ v ∈ X, G.graph.Adj u v := by
        obtain ⟨u, hu, v, hv, huv⟩ := hEdge
        exact ⟨v, hv, u, hu, huv.symm⟩
      exact ⟨Y, X, hYS, hXS, hYne, hXne, hXY.symm, hY, hX, hEdge',
        fun i => (hEither i).symm, fun i hi => (hd i hi).symm, h4⟩
  clear hXS hYS hXne hYne hXY hX hY hEdge hEither hDouble X Y
  have hHB : H ⊆ B := fun _ hz => hSB (hHS hz)
  have hLB : L ⊆ B := fun _ hz => hSB (hLS hz)
  have hMB (i : Fin 7) : t i ∈ M i ∧ M i ⊆ insert (t i) B :=
    ⟨(hM i).1, (hM i).2.1⟩
  have hMS (i : Fin 7) : Disjoint (M i) S := (hM i).2.2.1
  have hFixed (i : Fin 7) (hi : i ∉ ({0,2,3} : Finset (Fin 7))) :
      M i = {t i} :=
    (hM i).2.2.2.1 ((htW i).2 hi)
  have hMconn (i : Fin 7) (u) (hu : u ∈ M i) (v) (hv : v ∈ M i) :
      Within G.graph (fun z => z ∈ M i) u v :=
    (hM i).2.2.2.2 u hu v hv
  have hMsep (i : Fin 7) : Disjoint (M i) H ∧ Disjoint (M i) L := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro z hzM hzH
      exact Finset.disjoint_left.mp (hMS i) hzM (hHS hzH)
    · apply Finset.disjoint_left.mpr
      intro z hzM hzL
      exact Finset.disjoint_left.mp (hMS i) hzM (hLS hzL)
  have hGrowConn :
      ∀ U ∈ [H, L], ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y := by
    intro U hU
    have hCases : U = H ∨ U = L := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hU
    rcases hCases with hUH | hUL
    · rw [hUH]
      exact hH
    · rw [hUL]
      exact hL
  let Touch (Q : Finset (Fin G.n)) (i : Fin 7) : Prop :=
    ∃ v ∈ Q, ∃ u ∈ M i, G.graph.Adj v u
  have hTouch (i : Fin 7) (Q : Finset (Fin G.n)) (hc : Contact i Q) : Touch Q i := by
    obtain ⟨u, hu, v, hv, huv⟩ := hc
    exact ⟨v, hv, u, hu, huv.symm⟩
  have hTouch4 : Touch H 4 := hTouch 4 H hH4
  have hTouchBoth (i : Fin 7) (hi : i ∈ ([0, 2, 3] : List (Fin 7))) :
      Touch H i ∧ Touch L i := by
    have hif : i ∈ ({0,2,3} : Finset (Fin 7)) := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton] using hi
    exact ⟨hTouch i H (hBoth i hif).1, hTouch i L (hBoth i hif).2⟩
  have hTouchEither (i : Fin 7) : Touch H i ∨ Touch L i :=
    (hContact i).imp (hTouch i H) (hTouch i L)
  first
  | apply PaperFour.CTenFinishWithTransportedTwoSets.cten_finish_with_transported_two_sets
      (G := G) (A := A) (B := B) (T := T) (S := S) (t := t) (M := M) (H := H) (L := L)
  | apply PaperFour.CTenFinishWithTransportedTwoSets.cten_finish_with_transported_two_sets
      (G := G) (A := A) (B := B) (t := t) (M := M) (H := H) (L := L)
  | apply PaperFour.CTenFinishWithTransportedTwoSets.cten_finish_with_transported_two_sets
      (G := G) (A := A) (B := B) (t := t) (H := H) (L := L)
  | apply PaperFour.CTenFinishWithTransportedTwoSets.cten_finish_with_transported_two_sets
      (G := G) (A := A) (B := B) (t := t) (M := M) (X := H) (Y := L)
  | apply PaperFour.CTenFinishWithTransportedTwoSets.cten_finish_with_transported_two_sets
      (G := G) (A := A) (B := B) (t := t)
  | apply PaperFour.CTenFinishWithTransportedTwoSets.cten_finish_with_transported_two_sets
  | apply PaperFour.cten_finish_with_transported_two_sets
  all_goals
    first
    | assumption
    | exact hA _ (by decide)
    | exact hFixed _ (by decide)
    | solve_by_elim (config := { maxDepth := 2 }) only
        [hMB, hMsep, hMS, hMconn, hMM, hContact, hBoth, hTouchBoth, hTouchEither,
         hFixed, hH, hL, hHB, hLB, htAB, And.intro, Disjoint.symm]
    | intro i hi
      exact hA i (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi)

end PaperFour.CTenFinalMinorFromSelectedTripod

#print axioms PaperFour.CTenFinalMinorFromSelectedTripod.cten_final_minor_from_selected_tripod
