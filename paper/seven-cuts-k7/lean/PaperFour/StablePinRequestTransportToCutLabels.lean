import PaperFour.TwoAdjacentSetsFromSelectedTripod
import PaperFour.SmallCutOrder
import PaperFour.SideBoundary

namespace PaperFour.StablePinRequestTransportToCutLabels
open C21 C21.Graph Finset
open scoped Classical
theorem stable_pin_request_transport_to_cut_labels : ∀ (G : Graph) (T A B Q E : Finset (Fin G.n)), let W := T \ Q; let conn := fun (J : Finset (Fin G.n)) => ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun v => v ∈ J) a b; let touch := fun (J J' : Finset (Fin G.n)) => ∃ a ∈ J, ∃ b ∈ J', G.graph.Adj a b; KConnected 7 G → T.card = 7 → G.Separated A B → A.Nonempty → B.Nonempty → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → Q ⊆ T → Q.card = 3 → E ⊆ A → 3 ≤ E.card → (G.boundary E).card = 7 → W ⊆ G.boundary E → conn E → (∃ X Y : Finset (Fin G.n), X ⊆ E ∧ Y ⊆ E ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ conn X ∧ conn Y ∧ ∀ w ∈ G.boundary E \ W, touch {w} X ∧ touch {w} Y) → ∃ (H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)), H ⊆ E ∧ L ⊆ E ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ conn H ∧ conn L ∧ touch H L ∧ (∀ w ∈ T, w ∈ M w ∧ M w ⊆ insert w A ∧ Disjoint (M w) E ∧ (w ∈ W → M w = {w}) ∧ conn (M w)) ∧ (∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → Disjoint (M w) (M w')) ∧ (∀ w ∈ Q, touch (M w) H ∧ touch (M w) L) ∧ (∀ w ∈ W, touch (M w) H ∨ touch (M w) L) := by
  classical
  intro G T A B Q E
  dsimp only
  intro hK hT hSep hA hB hPart hQT _hQ hEA hE hBE hWE hConn hTripod
  have hmem (v : Fin G.n) :
      v ∈ G.boundary A ↔ v ∉ A ∧ ∃ a ∈ A, G.graph.Adj a v := by
    first
    | exact mem_vertexBoundary G.graph A v
    | exact C21.mem_vertexBoundary G.graph A v
    | exact C21.Graph.mem_boundary G A v
    | simp [C21.Graph.boundary, C21.Graph.neighbours, and_comm] <;> done
    | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        and_comm] <;> done
    | exact?
    | have hsym (a b : Fin G.n) (h : G.graph.Adj a b) : G.graph.Adj b a :=
        h.symm
      constructor <;> intro hv <;>
        simp [C21.Graph.boundary, C21.Graph.neighbours] at hv ⊢ <;> aesop
    | have hsym (a b : Fin G.n) (h : G.graph.Adj a b) : G.graph.Adj b a :=
        h.symm
      constructor <;> intro hv <;>
        simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] at hv ⊢ <;>
        grind
  have hAT : G.boundary A ⊆ T := by
    intro v hv
    obtain ⟨hvA, a, ha, hav⟩ := (hmem v).mp hv
    exact (hPart v).mpr ⟨hvA, fun hvB => hSep.2 a ha v hvB hav⟩
  have hBoundary : G.boundary A = T := by
    apply Finset.eq_of_subset_of_card_le hAT
    rw [hT]
    exact hK.2 A B hA hB hSep
  have hWA : T \ Q ⊆ G.boundary A := by
    rw [hBoundary]
    intro w hw
    exact (Finset.mem_sdiff.mp hw).1
  have hCard : Fintype.card (↑T : Type) = 7 := by
    simpa using hT
  let e : (↑T : Type) ≃ Fin 7 :=
    (Fintype.equivFin (↑T : Type)).trans (finCongr hCard)
  let t : Fin 7 → Fin G.n := fun i => (e.symm i).val
  have hLabel (w : Fin G.n) (hw : w ∈ T) : t (e ⟨w, hw⟩) = w := by
    change (e.symm (e ⟨w, hw⟩)).val = w
    rw [e.symm_apply_apply]
  have ht : Function.Injective t := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  have hRange (w : Fin G.n) : w ∈ G.boundary A ↔ ∃ i, t i = w := by
    rw [hBoundary]
    constructor
    · intro hw
      exact ⟨e ⟨w, hw⟩, hLabel w hw⟩
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact (e.symm i).property
  obtain ⟨N, H, L, hHE, hLE, hH, hL, hHL, hConnH, hConnL, hTouch,
      hN, hDisjoint, hEither, hBoth⟩ :=
    TwoAdjacentSetsFromSelectedTripod.two_adjacent_sets_from_selected_tripod
      G A E (T \ Q) t hK hEA hE hConn hBE hWA hWE ht hRange (by
        obtain ⟨U, V, hUE, hVE, hU, hV, hUV, hcU, hcV, hContacts⟩ := hTripod
        refine ⟨U, V, hUE, hVE, hU, hV, hUV, hcU, hcV, ?_⟩
        intro d hd
        obtain ⟨⟨a, ha, u, hu, hau⟩, ⟨b, hb, v, hv, hbv⟩⟩ := hContacts d hd
        rw [Finset.mem_singleton] at ha hb
        rw [ha] at hau
        rw [hb] at hbv
        exact ⟨⟨u, hu, hau⟩, ⟨v, hv, hbv⟩⟩)
  let M : Fin G.n → Finset (Fin G.n) := fun w =>
    if hw : w ∈ T then N (e ⟨w, hw⟩) else ∅
  have hM (w : Fin G.n) (hw : w ∈ T) : M w = N (e ⟨w, hw⟩) := by
    simp only [M, dif_pos hw]
  refine ⟨H, L, M, hHE, hLE, hH, hL, hHL, hConnH, hConnL, hTouch,
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hM w hw]
    simpa only [hLabel w hw] using hN (e ⟨w, hw⟩)
  · intro w hw w' hw' hne
    rw [hM w hw, hM w' hw']
    apply hDisjoint
    intro he
    exact hne (congrArg Subtype.val (e.injective he))
  · intro w hw
    have hwT : w ∈ T := hQT hw
    have hwUnpinned : t (e ⟨w, hwT⟩) ∉ T \ Q := by
      rw [hLabel w hwT]
      exact fun h => (Finset.mem_sdiff.mp h).2 hw
    rw [hM w hwT]
    exact hBoth _ hwUnpinned
  · intro w hw
    have hwT : w ∈ T := (Finset.mem_sdiff.mp hw).1
    rw [hM w hwT]
    exact hEither (e ⟨w, hwT⟩)

end PaperFour.StablePinRequestTransportToCutLabels

#print axioms PaperFour.StablePinRequestTransportToCutLabels.stable_pin_request_transport_to_cut_labels
