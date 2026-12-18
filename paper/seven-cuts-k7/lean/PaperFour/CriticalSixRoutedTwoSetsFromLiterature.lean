import PaperFour.CriticalSixSelectedTripodFromLiterature
import PaperFour.StablePinRequestTransportToCutLabels
import PaperFour.Bundle

namespace PaperFour.CriticalSixRoutedTwoSetsFromLiterature
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_routed_two_sets_from_literature : ∀ (G : Graph) (T A B Q : Finset (Fin G.n)) (p : Fin G.n → Bool), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → G.Separated A B → 2 ≤ A.card → B.Nonempty → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → Q ⊆ T → Q.card = 3 → (∀ x ∈ T \ Q, ∀ y ∈ T \ Q, G.graph.Adj x y → p x ≠ p y) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (Z : Type) (J : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u)); (∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 4 → Fin G.n), Function.Injective r → (∀ i : Fin 4, r i ∈ U) → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ r 0 ∈ X ∧ r 2 ∈ X ∧ r 1 ∈ Y ∧ r 3 ∈ Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) → ∃ (V : Finset (Fin G.n)) (H K : SimpleGraph (Fin G.n)) (P : Finset (Fin G.n) → Finset (Fin G.n)), (univ : Finset (Fin 4)).image r ⊆ V ∧ V ⊆ U ∧ (∀ i : Fin 4, H.Adj (r i) (r (i + 1))) ∧ planar (Option (Fin G.n)) (cone H ((univ : Finset (Fin 4)).image r)) ∧ (∀ x y : Fin G.n, J.Adj x y → K.Adj x y) ∧ (∀ F ∈ V.powersetCard 3, P F ⊆ U \ V) ∧ (∀ F ∈ V.powersetCard 3, ∀ D ∈ V.powersetCard 3, F ≠ D → Disjoint (P F) (P D)) ∧ (∀ x ∈ U \ V, ∃ F ∈ V.powersetCard 3, x ∈ P F) ∧ (∀ x y : Fin G.n, K.Adj x y → (x ∈ V ∧ y ∈ V ∧ H.Adj x y) ∨ ∃ F ∈ V.powersetCard 3, (x ∈ P F ∧ y ∈ P F ∪ F) ∨ (y ∈ P F ∧ x ∈ P F ∪ F))) → (∀ (V : Finset (Fin G.n)) (J : SimpleGraph (Option (↥V))), 3 ≤ V.card + 1 → planar (Option (↥V)) J → J.edgeFinset.card + 6 ≤ 3 * (V.card + 1)) → (∀ (V : Type) [Fintype V] (J : SimpleGraph V), planar V J → ∃ c : V → Fin 4, ∀ x y : V, J.Adj x y → c x ≠ c y) → (∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 3 → Fin G.n), Function.Injective r → let D := (univ : Finset (Fin 3)).image r; D ⊆ U → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → (∀ P Q : Finset (Fin G.n), P ∪ Q = U → D ⊆ P → (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ J.Adj x y) → ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧ (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card)) → let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n => J.Adj x y ∨ ∃ i : Fin 3, x = r i ∧ y = r (i + 1)); ¬ planar (Option (Fin G.n)) (cone H D) → ∃ X Y : Finset (Fin G.n), X ⊆ U \ D ∧ Y ⊆ U \ D ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y) ∧ (∀ d ∈ D, (∃ x ∈ X, J.Adj d x) ∧ (∃ y ∈ Y, J.Adj d y))) → let conn := fun (J : Finset (Fin G.n)) => ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun v => v ∈ J) a b; let touch := fun (J J' : Finset (Fin G.n)) => ∃ a ∈ J, ∃ b ∈ J', G.graph.Adj a b; ∃ (H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)), H ⊆ A ∧ L ⊆ A ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ conn H ∧ conn L ∧ touch H L ∧ (∀ w ∈ T, w ∈ M w ∧ M w ⊆ insert w A ∧ (w ∈ T \ Q → M w = {w}) ∧ conn (M w) ∧ Disjoint (M w) H ∧ Disjoint (M w) L) ∧ (∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → Disjoint (M w) (M w')) ∧ (∀ w ∈ Q, touch (M w) H ∧ touch (M w) L) ∧ (∀ w ∈ T \ Q, touch (M w) H ∨ touch (M w) L) := by
  intro G T A B Q p hcrit hK hT hsep hA hB part hQT hQ hp K33 planar cone web euler four rst conn touch
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hbd : G.boundary A = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hva, a, ha, hav⟩ := Bundle.boundary_mem_iff.mp hv
      exact (part v).mpr ⟨hva, fun hvb => hsep.2 a ha v hvb hav⟩
    · rw [hT]
      exact hK.2 A B hne hB hsep
  have hW : T \ Q ⊆ G.boundary A := by
    rw [hbd]
    exact sdiff_subset
  have hWcard : (T \ Q).card = 4 := by rw [card_sdiff_of_subset hQT, hT, hQ]
  obtain ⟨E, hEA, hE, hBE, hWE, hc, X, Y, hx, hy, nx, ny, hxy, cx, cy, pins⟩ :=
    PaperFour.CriticalSixSelectedTripodFromLiterature.critical_six_selected_tripod_from_literature
      G A B (T \ Q) p hcrit hK hsep hB hA (hbd.symm ▸ hT) hW hWcard hp web euler four rst
  have ht : ∀ w ∈ G.boundary E \ (T \ Q), touch {w} X ∧ touch {w} Y := by
    intro w hw
    obtain ⟨⟨x, hxx, ax⟩, y, hyy, ay⟩ := pins w hw
    exact ⟨⟨w, mem_singleton_self w, x, hxx, ax⟩, w, mem_singleton_self w, y, hyy, ay⟩
  obtain ⟨H,L,M,hH,hL,nH,nL,dis,cH,cL,edge,bags,pairs,both,either⟩ :=
    PaperFour.StablePinRequestTransportToCutLabels.stable_pin_request_transport_to_cut_labels
      G T A B Q E hK hT hsep hne hB part hQT hQ hEA hE hBE hWE hc
      ⟨X,Y,hx,hy,nx,ny,hxy,cx,cy,ht⟩
  refine ⟨H,L,M,hH.trans hEA,hL.trans hEA,nH,nL,dis,cH,cL,edge,?_,pairs,both,either⟩
  intro w hw
  obtain ⟨root,sub,d,fixed,c⟩ := bags w hw
  exact ⟨root,sub,fixed,c,Disjoint.mono_right hH d,Disjoint.mono_right hL d⟩

end PaperFour.CriticalSixRoutedTwoSetsFromLiterature

#print axioms PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
