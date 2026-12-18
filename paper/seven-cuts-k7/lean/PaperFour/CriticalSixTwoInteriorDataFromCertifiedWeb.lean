import PaperFour.CriticalSixTwoInteriorData
import PaperFour.CriticalSixNoThreeCutComponentsWithCertifiedWeb
import PaperFour.CertifiedWheelMinorFourColour

namespace PaperFour.CriticalSixTwoInteriorDataFromCertifiedWeb
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_two_interior_data_from_certified_web : ∀ (G : Graph) (T : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ v, G.neighbours v ≠ T) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (Z : Type) (J : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u)); (∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 4 → Fin G.n), Function.Injective r → (∀ i : Fin 4, r i ∈ U) → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ r 0 ∈ X ∧ r 2 ∈ X ∧ r 1 ∈ Y ∧ r 3 ∈ Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) → ∃ (V : Finset (Fin G.n)) (H K : SimpleGraph (Fin G.n)) (P : Finset (Fin G.n) → Finset (Fin G.n)), (univ : Finset (Fin 4)).image r ⊆ V ∧ V ⊆ U ∧ (∀ i : Fin 4, H.Adj (r i) (r (i + 1))) ∧ planar (Option (Fin G.n)) (cone H ((univ : Finset (Fin 4)).image r)) ∧ (∀ x y : Fin G.n, J.Adj x y → K.Adj x y) ∧ (∀ F ∈ V.powersetCard 3, P F ⊆ U \ V) ∧ (∀ F ∈ V.powersetCard 3, ∀ D ∈ V.powersetCard 3, F ≠ D → Disjoint (P F) (P D)) ∧ (∀ x ∈ U \ V, ∃ F ∈ V.powersetCard 3, x ∈ P F) ∧ (∀ x y : Fin G.n, K.Adj x y → (x ∈ V ∧ y ∈ V ∧ H.Adj x y) ∨ ∃ F ∈ V.powersetCard 3, (x ∈ P F ∧ y ∈ P F ∪ F) ∨ (y ∈ P F ∧ x ∈ P F ∪ F))) → (∀ (V : Type) [Fintype V] (J : SimpleGraph V), planar V J → ∃ k : V → Fin 4, ∀ x y : V, J.Adj x y → k x ≠ k y) → ∃ A B : Finset (Fin G.n), G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧ (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧ (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧ (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧ G.boundary A = T ∧ G.boundary B = T ∧ (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) := by
  intro G T hcrit hK hT hcut hnt K33 planar cone web four
  apply PaperFour.CriticalSixTwoInteriorData.critical_six_two_interior_data G T hcrit hK hT hcut hnt
  apply PaperFour.CriticalSixNoThreeCutComponentsWithCertifiedWeb.critical_six_no_three_cut_components_with_certified_web G T hcrit hK hT hcut web
  intro H W hp
  exact PaperFour.CertifiedWheelMinorFourColour.certified_wheel_minor_four_colour G.n H W hp four

end PaperFour.CriticalSixTwoInteriorDataFromCertifiedWeb

#print axioms PaperFour.CriticalSixTwoInteriorDataFromCertifiedWeb.critical_six_two_interior_data_from_certified_web
