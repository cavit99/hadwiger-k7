import Section6Pilot.Remaining67
import Section6Pilot.Close35619
import Section6Pilot.Close112468
namespace Section6Pilot.CutCensus
open C21 C21.Graph Finset
variable {G : Graph} {T A B : Finset (Fin G.n)}
def last65 := last67.filter (fun m => !([35619, 112468] : List Nat).contains m)
theorem size65 : last65.length = 65 := by decide +kernel

theorem remaining65 (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (cut : PaperFour.Cut G T) (sep : G.Separated A B)
    (outside : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (card : T.card = 7)
    (U V : Finset (Fin G.n)) (hu : U ⊆ T) (hv : V ⊆ T)
    (cu : U.card = 3) (cv : V.card = 3) (dis : Disjoint U V)
    (su : G.graph.IsIndepSet ↑U) (sv : G.graph.IsIndepSet ↑V) :
    ∃ m ∈ last65, ∃ t : Fin 7 ≃ ↥T, ∀ i j,
      G.graph.Adj (t i) (t j) ↔ Census.bit m i j = true := by
  obtain ⟨m,hm,t,adj⟩ := remaining67 lit crit conn cut sep outside ha hb card U V hu hv cu cv dis su sv
  have ne35619 : m ≠ 35619 := by
    rintro rfl
    exact Assemble35619.exclude lit crit conn cut sep outside ha hb adj
  have ne112468 : m ≠ 112468 := by
    rintro rfl
    exact Assemble112468.exclude lit crit conn cut sep outside ha hb adj
  exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [ne35619, ne112468]⟩,t,adj⟩
#print axioms remaining65
end Section6Pilot.CutCensus
