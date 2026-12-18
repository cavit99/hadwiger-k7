import PaperFour.TransportMenger
import PaperFour.TripodPartition
import PaperFour.TransportPaths
import PaperFour.TransportLabels

namespace PaperFour.TwoAdjacentSetsFromSelectedTripod
open C21 C21.Graph Finset
open scoped Classical
theorem two_adjacent_sets_from_selected_tripod : ∀ (G : Graph) (A E W : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), KConnected 7 G → E ⊆ A → 3 ≤ E.card → (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) → (G.boundary E).card = 7 → W ⊆ G.boundary A → W ⊆ G.boundary E → Function.Injective t → (∀ x, x ∈ G.boundary A ↔ ∃ i, t i = x) → (∃ U V : Finset (Fin G.n), U ⊆ E ∧ V ⊆ E ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ (∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) ∧ (∀ x ∈ V, ∀ y ∈ V, Within G.graph (fun z => z ∈ V) x y) ∧ (∀ d ∈ G.boundary E \ W, (∃ u ∈ U, G.graph.Adj d u) ∧ (∃ v ∈ V, G.graph.Adj d v))) → ∃ (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)), X ⊆ E ∧ Y ⊆ E ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ u ∈ X, ∃ v ∈ Y, G.graph.Adj u v) ∧ (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A ∧ Disjoint (M i) E ∧ (t i ∈ W → M i = {t i}) ∧ (∀ u ∈ M i, ∀ v ∈ M i, Within G.graph (fun z => z ∈ M i) u v)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∃ u ∈ M i, ∃ v ∈ X, G.graph.Adj u v) ∨ (∃ u ∈ M i, ∃ v ∈ Y, G.graph.Adj u v)) ∧ (∀ i, t i ∉ W → (∃ u ∈ M i, ∃ v ∈ X, G.graph.Adj u v) ∧ (∃ u ∈ M i, ∃ v ∈ Y, G.graph.Adj u v)) := by
  classical
  intro G A E W t hc hEA _ hE hEc hWA hWE htinj ht htripod
  have boundaryContact (B : Finset (Fin G.n)) (x : Fin G.n)
      (hx : x ∈ G.boundary B) : x ∉ B ∧ ∃ y ∈ B, G.graph.Adj x y := by
    first
    | have hx' : x ∈ C21.vertexBoundary G.graph B := hx
      obtain ⟨hout, y, hy, hadj⟩ := (C21.mem_vertexBoundary G.graph B x).mp hx'
      exact ⟨hout, y, hy, hadj.symm⟩
    | simpa only [C21.Graph.mem_boundary, C21.Graph.mem_neighbours,
        SimpleGraph.adj_comm, and_comm] using hx
    | simpa [C21.Graph.boundary, SimpleGraph.adj_comm, and_comm] using hx
    | simp only [C21.Graph.boundary, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_sdiff, Finset.mem_biUnion, C21.Graph.mem_neighbours,
        SimpleGraph.adj_comm] at hx ⊢
      aesop
  obtain ⟨U, V, hUE, hVE, hU, hV, hUV, hUc, hVc, hD⟩ := htripod
  obtain ⟨X, Y, _, _, hcover, hX, hY, hXY, hXc, hYc, hXYadj, hDX, hDY, hW⟩ :=
    PaperFour.TripodPartition.tripod_partition G E U V hE hUE hVE
      ⟨hU, hV, hUV, hUc, hVc⟩ (G.boundary E \ W) W
      (fun d hd => (hD d hd).1) (fun d hd => (hD d hd).2)
      (fun w hw => (boundaryContact E w (hWE hw)).2)
  have hXE : X ⊆ E := by
    intro x hx
    rw [← hcover]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hYE : Y ⊆ E := by
    intro y hy
    rw [← hcover]
    exact Finset.mem_union.mpr (Or.inr hy)
  have hAimage : G.boundary A = Finset.univ.image t := by
    ext x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using ht x
  have hAc : (G.boundary A).card = 7 := by
    rw [hAimage, Finset.card_image_of_injective _ htinj] <;> simp
  obtain ⟨r, s, N, hri, hsi, hr, hs, hN, hNd, hNc, hNt⟩ :=
    PaperFour.TransportPaths.transport_paths G A E hEA hAc hEc hc
  have hlabels := PaperFour.TransportLabels.transport_labels G A E W r s N
    hEA hWA hWE ⟨hri, hsi, hr, hs, hN, hNd, hNc, hNt⟩
  have htA (i : Fin 7) : t i ∈ G.boundary A := (ht (t i)).2 ⟨i, rfl⟩
  have hindex (i : Fin 7) : ∃ j, r j = t i := (hr (t i)).1 (htA i)
  choose f hf using hindex
  have hfi : Function.Injective f := by
    intro i j hij
    apply htinj
    calc
      t i = r (f i) := (hf i).symm
      _ = r (f j) := congrArg r hij
      _ = t j := hf j
  have liftContact (i : Fin 7) (B : Finset (Fin G.n))
      (h : ∃ v ∈ B, G.graph.Adj (s (f i)) v) :
      ∃ u ∈ N (f i), ∃ v ∈ B, G.graph.Adj u v :=
    ⟨s (f i), (hN (f i)).2.1, h⟩
  have bothContacts (i : Fin 7) (hi : t i ∉ W) :
      (∃ u ∈ N (f i), ∃ v ∈ X, G.graph.Adj u v) ∧
      (∃ u ∈ N (f i), ∃ v ∈ Y, G.graph.Adj u v) := by
    have hend : s (f i) ∈ G.boundary E \ W := by
      refine Finset.mem_sdiff.mpr ⟨(hs _).2 ⟨f i, rfl⟩, ?_⟩
      intro hw
      apply hi
      rw [← hf i]
      exact (hlabels (f i)).1.mpr hw
    exact ⟨liftContact i X (hDX _ hend), liftContact i Y (hDY _ hend)⟩
  refine ⟨fun i => N (f i), X, Y, hXE, hYE, hX, hY, hXY, hXc, hYc, hXYadj,
    ?_, ?_, ?_, bothContacts⟩
  · intro i
    have htout : t i ∉ E :=
      fun hi => (boundaryContact A (t i) (htA i)).1 (hEA hi)
    have hroot : t i ∈ N (f i) := by
      simpa only [hf i] using (hN (f i)).1
    have hsub : N (f i) ⊆ insert (t i) (A \ E) := by
      simpa only [hf i] using (hN (f i)).2.2
    refine ⟨hroot, ?_, ?_, ?_, hNc (f i)⟩
    · intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with heq | hd
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mp hd).1)
    · apply Finset.disjoint_left.mpr
      intro x hx hxE
      rcases Finset.mem_insert.mp (hsub hx) with heq | hd
      · apply htout
        simpa only [heq] using hxE
      · exact (Finset.mem_sdiff.mp hd).2 hxE
    · intro hi
      have hw : r (f i) ∈ G.boundary E := by
        rw [hf i]
        exact hWE hi
      simpa only [hf i] using hNt (f i) hw
  · intro i j hij
    exact hNd (f i) (f j) (fun heq => hij (hfi heq))
  · intro i
    by_cases hi : t i ∈ W
    · have hriW : r (f i) ∈ W := by
        rw [hf i]
        exact hi
      rcases hW _ ((hlabels (f i)).1.mp hriW) with hx | hy
      · exact Or.inl (liftContact i X hx)
      · exact Or.inr (liftContact i Y hy)
    · exact Or.inl (bothContacts i hi).1

end PaperFour.TwoAdjacentSetsFromSelectedTripod

#print axioms PaperFour.TwoAdjacentSetsFromSelectedTripod.two_adjacent_sets_from_selected_tripod
