import PaperFour.CSevenBothRowsFromCompulsoryCarrierRequests
import PaperFour.DegreeOneFinalMinorFromSelectedTripod
import PaperFour.CriticalSixNoSevenAtCut

namespace PaperFour.CSevenExcludedFromOrientedFailuresAndFinalTripod
open C21 C21.Graph Finset
open scoped Classical
theorem cseven_excluded_from_oriented_failures_and_final_tripod : ∀ (G : Graph) (A B T S : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → G.Separated A B → G.boundary B = T → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ k : Fin 7, t k = z) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let pair := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∪ T ∧ Y ⊆ U ∪ T ∧ Disjoint X Y ∧ X ∩ T = {t a,t b} ∧ Y ∩ T = {t c,t d} ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y); let I : Finset (Fin 7) := {2,3,4}; (∀ x ∈ ({1,6} : Finset (Fin 7)), (I.filter (fun j => ¬ pair A x j (if x = 1 then 6 else 1) 5)).card ≤ 2) → (∀ x ∈ ({1,6} : Finset (Fin 7)), ∀ j ∈ I, pair B x j 0 5) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)); let linked := fun (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns {q,e} g) ∧ ¬ linked {q,e,p}) → let W := T \ ({2,3,6} : Finset (Fin 7)).image t; S ⊆ B → 3 ≤ S.card → (G.boundary S).card = 7 → W ⊆ G.boundary S → (∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v) → (∃ H L : Finset (Fin G.n), H ⊆ S ∧ L ⊆ S ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ (∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v) ∧ (∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v) ∧ (∀ d ∈ G.boundary S \ W, (∃ u ∈ H, G.graph.Adj d u) ∧ (∃ v ∈ L, G.graph.Adj d v))) → False := by
  intro G A B T S t hcrit hconn hTcard hcut hsep hbndB hT ht hcover hind E hE pair I hA_fail hB_pair owns linked hfail W hSB hScard hbndS hWbnd hSconn htripod
  have hdisj : Disjoint A B := hsep.1
  have hTnot : ∀ i : Fin 7, t i ∉ A ∧ t i ∉ B := by
    intro i
    exact (hT (t i)).mp ((hcover (t i)).mpr ⟨i, rfl⟩)
  have hreq : ∀ x ∈ ({1,6} : Finset (Fin 7)), ∃ j ∈ I,
      pair A x j (if x = 1 then 6 else 1) 5 ∧ pair B x j 0 5 := by
    intro x hx
    have hcard : (I.filter (fun j => pair A x j (if x = 1 then 6 else 1) 5)).Nonempty := by
      have hIcard : I.card = 3 := by decide
      have hsum := Finset.card_filter_add_card_filter_not (s := I) (p := fun j => pair A x j (if x = 1 then 6 else 1) 5)
      have hfail_x := hA_fail x hx
      rw [← Finset.card_pos]
      omega
    rcases hcard with ⟨j, hj⟩
    rw [Finset.mem_filter] at hj
    exact ⟨j, hj.1, hj.2, hB_pair x hx j hj.1⟩
  have hrows := PaperFour.CSevenBothRowsFromCompulsoryCarrierRequests.cseven_both_rows_from_compulsory_carrier_requests
    G A B T t hcrit hsep hT ht hcover hind hE hreq hfail
  have hminor : C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    apply PaperFour.DegreeOneFinalMinorFromSelectedTripod.degree_one_final_minor_from_selected_tripod
      G A B T S t true hconn ht hcover hdisj hTnot hbndB hE hSB hScard hbndS hWbnd hSconn htripod
    intro x k hxk
    simp only [ite_true] at hxk
    have hx : x ∈ ({1,6} : Finset (Fin 7)) := by
      rcases hxk.1 with rfl | rfl <;> simp
    have hk : k ∈ I := by
      rcases hxk.2 with rfl | rfl <;> simp [I]
    exact hrows x hx k hk
  exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T hcrit hTcard hcut hminor

end PaperFour.CSevenExcludedFromOrientedFailuresAndFinalTripod

#print axioms PaperFour.CSevenExcludedFromOrientedFailuresAndFinalTripod.cseven_excluded_from_oriented_failures_and_final_tripod
